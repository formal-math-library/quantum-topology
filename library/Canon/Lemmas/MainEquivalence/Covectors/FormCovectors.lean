import Canon.Lemmas.MainEquivalence.Covectors.BaseChange
import Canon.Lemmas.MainEquivalence.Covectors.BundleForms
import Canon.Lemmas.MainEquivalence.Covectors.SplitThickenings

/-!
# Covectors of the stack of bundles from linear forms

A linear form on the vertical derivations over the overlap of two charts that kills those which
extend to one of the charts is a covector of the stack of bundles: its value on a tangent vector is
that on the Kodaira–Spencer class. All covectors arise in this way.

## Main definitions

* `ClassicalLanglands.BunG.TwoChartTorsor.AdjointForm.covector`: the covector of a linear form.

## Main results

* `ClassicalLanglands.BunG.TwoChartTorsor.AdjointForm.covector_apply`: its values.
* `ClassicalLanglands.BunG.TwoChartTorsor.AdjointForm.isMap_covector`: its images over other
  algebras.
* `ClassicalLanglands.BunG.TwoChartTorsor.AdjointForm.exists_covector_eq`: every covector arises.
-/

noncomputable section

open CategoryTheory AlgebraicGeometry HopfAlgebra TensorProduct RightComodule
open ClassicalLanglands.Picard (TwoChartCover)
open DerivedGeometry DerivedGeometry.ClassicalPrestack
open SatakeTheory.CoarseFunctor SatakeTheory.CoarseFunctor.Presentation

universe u

/-- Vertical derivations extend along maps of torsors. -/
theorem HopfAlgebra.AffineTorsor.Hom.exists_vertical_extend {k H B B' : Type u} [Field k]
    [CommRing H] [HopfAlgebra k H] [CommRing B] [Algebra k B] [CommRing B'] [Algebra k B']
    {ψ : B →ₐ[k] B'} {P : AffineTorsor k H B} {P' : AffineTorsor k H B'}
    (g : AffineTorsor.Hom ψ P P') (κ : P.vertical) :
    ∃ κ' : P'.vertical, ∀ a, κ'.1 (g.toAlgHom a) = g.toAlgHom (κ.1 a) := by
  obtain ⟨δ, hδ, h⟩ := ((ClassicalLanglands.BunG.TwoChartTorsor.isTorsorDerivation_vertical
    (AffineTorsor.Hom.id P) κ).postcomp (g' := g) (e := g) fun _ ↦ rfl).exists_extend_along g
      (e := AffineTorsor.Hom.id P') (fun b ↦ rfl) (fun a ↦ rfl) (d' := 0) (by simp) (by simp)
  obtain ⟨κ', hκ'⟩ := AffineTorsor.exists_vertical_eq (fun _ ↦ rfl) hδ
  exact ⟨κ', fun a ↦ (hκ' _).trans (h a)⟩

namespace ClassicalLanglands.BunG.TwoChartTorsor

variable {k H : Type u} [Field k] [IsAlgClosed k] [CommRing H] [HopfAlgebra k H]
  [Algebra.Smooth k H] {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  {C : TwoChartCover X.hom} {a b d : BunPoint X ((Spec (.of H)).asOver (Spec (.of k)))}
  {A : Restriction C a} {B : Restriction C b} {D : Restriction C d}

/-- The classes of a tangent vector along a composite of maps of bundles. -/
theorem IsLiftDifference.precomp_hom {m : b ⟶ d} {δ : b.algebra →ₗ[k] d.algebra}
    {κ : D.family.P.vertical} (h : IsLiftDifference (B.hom D m) δ κ) (n : a ⟶ b) {g : a ⟶ d}
    (hg : n ≫ m = g) : IsLiftDifference (A.hom D g) (δ ∘ₗ n.map.hom.toLinearMap) κ := by
  subst hg
  rw [A.hom_comp B D]
  exact h.precomp _

/-- The classes of a tangent vector over another algebra. -/
theorem IsLiftDifference.postcomp_hom {m : a ⟶ b} {δ : a.algebra →ₗ[k] b.algebra}
    {κ : B.family.P.vertical} (h : IsLiftDifference (A.hom B m) δ κ) (n : b ⟶ d) {g : a ⟶ d}
    (hg : m ≫ n = g) {κ' : D.family.P.vertical}
    (hκ : ∀ a, κ'.1 ((B.hom D n).map a) = (B.hom D n).map (κ.1 a)) :
    IsLiftDifference (A.hom D g) (n.map.hom.toLinearMap ∘ₗ δ) κ' := by
  subst hg
  rw [A.hom_comp B D]
  exact h.postcomp _ hκ

namespace AdjointForm

variable (l : AdjointForm B.family) {μ : H →ₗ[k] k} (hμ : IsNormalizedIntegral μ)

/-- **The covector of a linear form** on the vertical derivations over the overlap. -/
def covector : Covector (X := bunStack X ((Spec (.of H)).asOver (Spec (.of k)))) b where
  toFun w g := l.onTangentVectors ((restriction C w).hom B g) hμ
  map_comp w w' m g D := by
    obtain ⟨κ, hκ⟩ := exists_isLiftDifference hμ ((restriction C w').hom B g) D.2
    exact (l.onTangentVectors_eq hμ (hκ.precomp_hom m rfl)).trans (l.onTangentVectors_eq hμ hκ).symm

/-- The value of the covector on a tangent vector is the value of the form on its class. -/
theorem covector_apply {g : a ⟶ b} {D : tangentVectors g.map.hom} {κ : B.family.P.vertical}
    (hκ : IsLiftDifference (A.hom B g) D.1 κ) : (l.covector hμ).toFun g D = l.toFun κ :=
  l.onTangentVectors_eq hμ (hκ.precomp_hom (𝟙 _) (Category.id_comp _))

/-- **Images of covectors** over another algebra. -/
theorem isMap_covector {l' : AdjointForm D.family} {u : b ⟶ d}
    (h : ∀ (κ : B.family.P.vertical) (κ' : D.family.P.vertical),
      (∀ a, κ'.1 ((B.hom D u).map a) = (B.hom D u).map (κ.1 a)) →
        l'.toFun κ' = u.map.hom (l.toFun κ)) : (l.covector hμ).IsMap u (l'.covector hμ) := by
  intro w g E
  obtain ⟨κ, hκ⟩ := exists_isLiftDifference hμ ((restriction C w).hom B g) E.2
  obtain ⟨κ', hκ'⟩ := (B.hom D u).homOverlap.exists_vertical_extend κ
  rw [l.covector_apply hμ hκ]
  exact (l'.covector_apply hμ (g := g ≫ u) (hκ.postcomp_hom u rfl hκ')).trans (h κ κ' hκ')

/-- **Every covector of the stack of bundles** is that of a linear form. -/
theorem exists_covector_eq
    (ξ : Covector (X := bunStack X ((Spec (.of H)).asOver (Spec (.of k)))) b) :
    ∃ l : AdjointForm B.family, l.covector hμ = ξ := by
  obtain ⟨l, hl⟩ := B.exists_adjointForm hμ ξ
  refine ⟨l, Covector.ext_apply fun w g D ↦ ?_⟩
  obtain ⟨κ, hκ⟩ := exists_isLiftDifference hμ ((restriction C w).hom B g) D.2
  exact (l.covector_apply hμ hκ).trans (hl _ g D κ hκ).symm

end AdjointForm

end ClassicalLanglands.BunG.TwoChartTorsor
