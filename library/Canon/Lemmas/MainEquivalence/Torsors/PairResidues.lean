import Canon.Lemmas.MainEquivalence.Regular.ChartFunctions
import Canon.Lemmas.FurtherProofs.SemistableCriterion.DedekindCharts
import Canon.MainEquivalence.GluedAtlas

/-!
# Linear forms of split pairs as residues at given points

The linear forms of the split pair of a torus bundle are sums of residues off the first chart. Let
the pair have no zeros. If a function on the overlap is the difference of functions on the charts
with poles at given points, then its values under the linear forms are sums of residues at these
points, by the residue theorem.

## Main result

* `LanglandsStatement.TorusFrame.IsPair.eq_sum_placeResidue`
-/

universe u

open CategoryTheory AlgebraicGeometry AlgebraicSet ClassicalLanglands CurveField HopfAlgebra
  KaehlerDifferential SatakeTheory.MainEquivalence TensorProduct
open Multiplicative (ofAdd)

namespace LanglandsStatement.TorusFrame.IsPair

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {H : Type u} [CommRing H]
  [HopfAlgebra k H] [Algebra.FiniteType k H] {Λ : Type u} [AddCommGroup Λ] [Module.Free ℤ Λ]
  [Module.Finite ℤ Λ] {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  {ι Y : Type u} [AddCommGroup Y] {D : CellDatum k H ι Λ Y} {b : D.P.Base} {P : BorelTorus k H Λ}
  {F : SchemeTorsor P.torusGroup X} {w : TorusFrame F} {l : ι → Module.Dual k w.curve.A}
  {p : RootPair X D b}

/-- **The linear forms of a pair without zeros are sums of residues** at any points of the second
chart, on functions that are the difference of functions on the charts off these points. -/
theorem eq_sum_placeResidue (hp : w.IsPair l p) (hz : ∀ i y, p.zeros i y = 0) {J : Type*}
    [Fintype J] {c : J → Place k (FunctionField X)} (hc : Function.Injective c)
    (hc' : ∀ j, (FunctionField.ofOverlap w.cover (w.curve.coord k))⁻¹ ∈ (c j).ring) (i : b.support)
    {f₀ f₁ : FunctionField X}
    (h₀ : ∀ y, FunctionField.ofOverlap w.cover (w.curve.coord k) ∈ y.ring → y ∉ Set.range c →
      f₀ ∈ y.ring)
    (h₁ : ∀ y, (FunctionField.ofOverlap w.cover (w.curve.coord k))⁻¹ ∈ y.ring → y ∉ Set.range c →
      f₁ ∈ y.ring) {g : w.curve.A}
    (hg : FunctionField.ofOverlap w.cover (1 ⊗ₜ g) =
      f₀ - FunctionField.ofOverlap w.cover (1 ⊗ₜ w.point (ofAdd (D.P.root i))) * f₁) :
    l i g = ∑ j, placeResidue (c j)
      (f₁ • FunctionField.ofOverlap w.cover (1 ⊗ₜ w.point (ofAdd (D.P.root i))) • p.form i) := by
  classical
  have := w.cover.isDedekindDomain₀ k
  have := w.cover.isDedekindDomain₁ k
  generalize hγ : FunctionField.ofOverlap w.cover (1 ⊗ₜ w.point (ofAdd (D.P.root i))) = γ at *
  let t := FunctionField.ofOverlap w.cover (w.curve.coord k)
  have hη {y : Place k (FunctionField X)} (hy : t ∈ y.ring) : p.form i ∈ regularForms y := by
    have h := hz i y
    rw [SplitPair.zeros, hp.divisor_eq_zero hy, formDivisor_apply, AddMonoidHom.zero_apply,
      add_zero] at h
    rw [← one_smul (FunctionField X) (p.form i), smul_mem_regularForms_iff y (p.form_ne_zero i),
      h, neg_zero, mem_ordGE, ord_one]
    exact .inr le_rfl
  have hγη {y : Place k (FunctionField X)} (hy : t ∉ y.ring) : γ • p.form i ∈ regularForms y := by
    have h := hz i y
    rw [SplitPair.zeros, map_neg, hp.divisor_eq hy, formDivisor_apply, neg_neg, hγ] at h
    rw [smul_mem_regularForms_iff y (p.form_ne_zero i), neg_eq_of_add_eq_zero_right h, mem_ordGE]
    exact .inr le_rfl
  have key (y : Place k (FunctionField X)) : placeResidue y (f₀ • p.form i) =
      (∑ᶠ _ : t ∉ y.ring, placeResidue y (FunctionField.ofOverlap w.cover (1 ⊗ₜ g) • p.form i)) +
        ∑ᶠ _ : y ∈ Set.range c, placeResidue y (f₁ • γ • p.form i) := by
    have hf : f₀ • p.form i =
        FunctionField.ofOverlap w.cover (1 ⊗ₜ g) • p.form i + f₁ • γ • p.form i := by
      rw [hg, smul_smul, ← add_smul, mul_comm f₁, sub_add_cancel]
    rw [finsum_eq_if, finsum_eq_if]
    split_ifs with hy hy' hy'
    · obtain ⟨j, rfl⟩ := hy'
      rw [hf, map_add, placeResidue_eq_zero (smul_mem_regularForms
        (((isFunctionField_ofOverlap w.cover).mem_range_iff _).1 ⟨_, rfl⟩ _ hy (hc' j)) (hη hy))]
    · rw [add_zero, placeResidue_eq_zero (smul_mem_regularForms (h₀ y hy hy') (hη hy))]
    · rw [hf, map_add]
    · rw [hf, map_add, placeResidue_eq_zero (smul_mem_regularForms
        (h₁ y ((y.ring.mem_or_inv_mem _).resolve_left hy) hy') (hγη hy))]
  have h := finsum_placeResidue_eq_zero (f₀ • p.form i)
  rw [finsum_congr key, finsum_add_distrib
    ((finite_setOf_notMem t).subset fun y hy => by_contra fun h => hy (by simp [not_not.1 h]))
    ((Set.finite_range c).subset fun y hy => by_contra fun h => hy (by simp [h])), ← hp.eq_finsum,
    finsum_mem_range hc, finsum_eq_sum_of_fintype, neg_add_eq_zero] at h
  exact h

end LanglandsStatement.TorusFrame.IsPair
