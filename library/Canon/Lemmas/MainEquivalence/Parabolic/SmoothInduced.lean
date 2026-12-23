import Canon.Lemmas.MainEquivalence.Parabolic.AttractorCohomology
import Canon.Lemmas.MainEquivalence.Parabolic.NormalMatrix
import Canon.Lemmas.MainEquivalence.Reduction.UniversalSmooth

/-!
# Universal families of parabolic reductions are smooth over the stack of bundles

Let `P` be the attractor of a one-parameter group `l` of automorphisms of a reductive group `G` in
characteristic zero, and `M` the subgroup of fixed points. Let a family `F` of `M`-torsors on a
curve be smooth over the stack of `M`-torsors and let its bundle of the part of negative degree of
the Lie algebra have no first cohomology. Then the universal family of `P`-torsors with the family
`F` of `M`-torsors induces a family of `G`-torsors that is smooth over the stack of `G`-torsors.

## Main results

* `SatakeTheory.Parabolic.surjective_cech_normalComatrix`: the normal bundle has no first cohomology.
* `SatakeTheory.Parabolic.hasThickeningLifts_of_universal`: the smoothness.
-/

noncomputable section

universe u

open HopfAlgebra PositiveGradedBialgebra RightComodule LanglandsSpectral ClassicalLanglands.BunG
open ClassicalLanglands.Picard (TwoChartCurve)
open scoped TensorProduct

namespace SatakeTheory.Parabolic

variable {k H X : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H]
  [AddCommGroup X] {T : CharacterAction k H X} {l : X →+ ℤ} {n m : ℕ}
  {b : Module.Basis (Fin n) k (PointDerivation k H)} {x : Fin n → X}
  (hb : ∀ j, IsHomogeneous T (b j) (x j)) {c : Fin n → Fin n → H}
  (hc : ∀ j, adjointCoact k H (b j) = ∑ i, b i ⊗ₜ c i j) {s : Fin m → Fin n}
  (hcm : FDComod.IsComatrix (k := k) c) (hs : Function.Injective s)
  (hr : ∀ i, i ∈ Set.range s ↔ l (x i) < 0)
include hb hc hcm hs hr

/-- **The normal bundle of a parabolic reduction** has no first cohomology if the bundle of the part
of negative degree of the Lie algebra, for the torsors of the fixed subgroup, has none. -/
theorem surjective_cech_normalComatrix [CharZero k] {C : TwoChartCurve k} {R : Type u} [CommRing R]
    [Algebra k R] {V : TwoChartTorsor (H ⧸ fixedIdeal T l) C R}
    {E : TwoChartTorsor (H ⧸ attractorIdeal T l) C R} (v : FamilyAlong (leviHom T l) V E)
    (h : Function.Surjective (V.cech (fun i j ↦
      inclusionHom (k := k) (attractorIdeal_le_fixedIdeal T l) (normalComatrix T l c s i j)) 0)) :
    Function.Surjective (E.cech (normalComatrix T l c s) 0) :=
  surjective_cech_of_levi (x := fun i ↦ -x (s i))
    (fun i j ↦ by
      rw [neg_sub_neg]
      exact antipode_mem_grading T (mem_grading_sub hb hc _ _))
    (isNormalMatrix_normalComatrix l hb hc hcm hs hr).isComatrix_normal v 0 h

variable [IsAlgClosed k] [CharZero k] {μ : H →ₗ[k] k} (hμ : IsNormalizedIntegral μ)
include hμ

/-- **Parabolic families are smooth over the stack of bundles.** -/
theorem hasThickeningLifts_of_universal {C : TwoChartCurve k}
    {F : ChartFamily (H ⧸ fixedIdeal T l) C} (hF : F.family.HasThickeningLifts)
    (h : Function.Surjective (F.family.cech (fun i j ↦
      inclusionHom (k := k) (attractorIdeal_le_fixedIdeal T l) (normalComatrix T l c s i j)) 0))
    {E : ChartFamily (H ⧸ attractorIdeal T l) C} (κ : ChartFamily.MapAlong (leviHom T l) F E)
    (hκ : ∀ (D : ChartFamily (H ⧸ attractorIdeal T l) C)
      (κ' : ChartFamily.MapAlong (leviHom T l) F D), ∃! f : E ⟶ D, κ.comp f = κ')
    {G : TwoChartTorsor H C E.base} (g : FamilyAlong
      (Bialgebra.Quotient.mkBialgHom (R := k) (attractorIdeal T l)) G E.family) :
    G.HasThickeningLifts := by
  have : Algebra.Smooth k H := smooth_of_charZero
  have : Algebra.Smooth k (H ⧸ attractorIdeal T l) := smooth_of_charZero
  have : Algebra.FinitePresentation k (H ⧸ fixedIdeal T l) :=
    Algebra.FinitePresentation.of_finiteType.1 inferInstance
  have hM := isNormalMatrix_normalComatrix l hb hc hcm hs hr
  obtain ⟨V, ⟨v⟩⟩ := nonempty_familyAlong (leviHom T l) E.family
  obtain ⟨w, -⟩ := v.exists_mapAlong_eq κ
  exact g.hasThickeningLifts hμ Ideal.Quotient.mk_surjective
    (ChartFamily.hasThickeningLifts_of_universal hF κ hκ) hM
    (surjective_cech_normalComatrix hb hc hcm hs hr v
      (w.map.surjective_cech (isComatrix_comp _ hM.isComatrix_normal) h))

end SatakeTheory.Parabolic

end
