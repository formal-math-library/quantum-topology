import Canon.Lemmas.MainEquivalence.Chart.AtlasSlice
import Canon.Lemmas.MainEquivalence.Chart.VacuumCoordinates
import Canon.Lemmas.MainEquivalence.VacuumFibre.RootedMaps

/-!
# The atlas of bundles along cocycles in a chart of the gerbe of square roots

The bundles along cocycles of the positive roots are those of a chart of the stack of bundles where
the coordinates of weight at most zero vanish. Over polynomials all square roots of a line are
isomorphic, so the same holds for charts of the gerbe of square roots of a line.

## Main results

* `LanglandsStatement.TorusFrame.RootCocycles.exists_hom_rootPoint`
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory AlgebraicGeometry Module
open HopfAlgebra TensorProduct ClassicalLanglands ClassicalLanglands.BunG
open SatakeTheory.CoarseFunctor SatakeTheory.CoarseFunctor.Presentation

namespace LanglandsStatement.TorusFrame.RootCocycles

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {H : Type u} [CommRing H]
  [HopfAlgebra k H] [Algebra.FinitePresentation k H] {Λ : Type u} [AddCommGroup Λ]
  [Module.Free ℤ Λ] [Module.Finite ℤ Λ] {P : BorelTorus k H Λ}
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  {F : SchemeTorsor P.torusGroup X} {w : TorusFrame F} {ι Y : Type u} [AddCommGroup Y]
  {D : CellDatum k H ι Λ Y} (c : w.RootCocycles D)

/-- **The atlas as a slice of a chart of the gerbe of square roots**: it is the locus where the
coordinates of weight at most zero vanish. The character of the chart is linear on it. -/
theorem exists_hom_rootPoint {a : BunUnipotentPoint P X F} {x : Fin c.number → a.borel.algebra}
    (hx : Function.Bijective (MvPolynomial.aeval (R := k) x))
    (ha : w.IsGluedBy a (w.gluing D c.index c.value x)) {T₀ : TwoChartTorsor H w.curve k}
    {η : Fin c.number → nilpotentDerivations T₀.P}
    (hη : ∀ (R : Type u) [CommRing R] [Algebra k R] (T₁ : TwoChartTorsor H w.curve R)
      (q : TwoChartTorsor.Hom (Algebra.ofId k R) T₀ T₁) (x : Fin c.number → R),
      (T₁.twist (paramExp q η x)).IsGluedBy (w.gluing D c.index c.value x))
    {L : StackLine (bunStack X ((Spec (.of H)).asOver (Spec (.of k))))}
    {R : Type u} [CommRing R] [Algebra k R] {d n : ℕ} (V : RootedChart L T₀ R d (c.number + n))
    (hV : ∀ i a, V.toPoint.map ((V.derivation (i.castAdd n)).1 a) = (η i).1 (V.toPoint.map a))
    (hw : ∀ i, 0 < V.weight (Fin.castAdd n i)) (hw' : ∀ i, V.weight (Fin.natAdd _ i) ≤ 0)
    {f : Dual k (Module.End k T₀.P)} (hf : ∀ i, V.weights i ≠ 1 → V.values f i = 0)
    {M : ModuleCat.{u} ((bunStack X ((Spec (.of H)).asOver (Spec (.of k)))).p.obj a.groupPoint)}
    {hM : Module.Invertible _ M} {s : M →ₗ[_] M →ₗ[_] L.module a.groupPoint}
    {hs : Function.Surjective (TensorProduct.lift s)} :
    ∃ g : V.rootPoint ⟶ (⟨a.groupPoint, M, hM, s, hs⟩ : SquareRootPoint L),
      Function.Surjective ((squareRootGerbe L).p.map g).hom ∧
      RingHom.ker ((squareRootGerbe L).p.map g).hom.toRingHom =
        Ideal.span ((V.rootWeighted _ hf).coord '' {i | (V.rootWeighted _ hf).weight i ≤ 0}) ∧
      -∑ i, (V.rootWeighted _ hf).value i •
        ((squareRootGerbe L).p.map g).hom ((V.rootWeighted _ hf).coord i) =
          -∑ i, f (η i).1 • x i := by
  obtain ⟨g, hg, hgx, hker⟩ := c.exists_hom_groupPoint hx ha hη V hV hw
  obtain ⟨μ, rfl⟩ := MainEquivalence.exists_hom_ofGenerator_of_iso
    (⟨a.groupPoint, M, hM, s, hs⟩ : SquareRootPoint L)
    (CommAlgCat.isoMk (AlgEquiv.ofBijective _ hx).symm) V.span_generator g
  refine ⟨μ, hg, hker.trans (congrArg Ideal.span (Set.ext fun r ↦ ?_)), congrArg Neg.neg ?_⟩
  · constructor
    · rintro (⟨i, rfl⟩ | ⟨i, rfl⟩)
      · exact ⟨i.castAdd _, (V.weights_castAdd i).le, V.coordinates_coord_castAdd i⟩
      · exact ⟨(i.natAdd _).natAdd _, (V.weights_natAdd _).trans_le (hw' i),
          V.coordinates_coord_natAdd _⟩
    · rintro ⟨i, hi : V.weights i ≤ 0, rfl⟩
      induction i using Fin.addCases with
      | left i => exact Or.inl ⟨i, (V.coordinates_coord_castAdd i).symm⟩
      | right i =>
        induction i using Fin.addCases with
        | left i => exact absurd ((V.weights_natAdd _).symm.trans_le hi) (hw i).not_ge
        | right i => exact Or.inr ⟨i, (V.coordinates_coord_natAdd _).symm⟩
  · change ∑ i, V.values f i • μ.point.map.hom (V.coordinates.coord i) = _
    have h₁ (i : Fin n) : V.values f ((i.natAdd _).natAdd _) = 0 := hf _ (by
      rw [V.weights_natAdd]
      exact ((hw' i).trans_lt one_pos).ne)
    have h₂ (i : Fin c.number) : (V.pointDerivation (i.castAdd n)).1 = (η i).1 :=
      V.pointDerivation_eq (η i).2.1 (hV i)
    rw [Fin.sum_univ_add, Fin.sum_univ_add]
    simp only [V.values_castAdd, zero_smul, Finset.sum_const_zero, zero_add, h₁, add_zero,
      V.values_natAdd, h₂, V.coordinates_coord_natAdd]
    exact Finset.sum_congr rfl fun i _ ↦ congrArg _ (hgx i)

end LanglandsStatement.TorusFrame.RootCocycles
