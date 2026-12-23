import Canon.Lemmas.MainEquivalence.CurveBundle.BundleParts
import Canon.Lemmas.MainEquivalence.DeepBundles.HighestWeightBlocks
import Canon.Lemmas.MainEquivalence.Parabolic.SmoothBundle
import Canon.Lemmas.MainEquivalence.Truncation.OpenUnions
import Canon.MainEquivalence.LeviType

/-!
# The type of a bundle under a Levi subgroup

The bundles under a Levi subgroup with given degrees for the highest weights that are characters of
the subgroup, and with vanishing first cohomology of the other parts, are an open part of the stack
of bundles on a curve.

## Main results

* `HopfAlgebra.CellDatum.HasLeviType.of_hom`: members of a family have the type of the family.
* `HopfAlgebra.CellDatum.isOpenPart_hasLeviType`: the type is an open condition.
-/

noncomputable section

universe u

open AlgebraicGeometry CategoryTheory ClassicalLanglands ClassicalLanglands.BunG DerivedGeometry
open LanglandsSpectral MainEquivalence SatakeTheory.Parabolic
open ClassicalLanglands.Picard (TwoChartCover TwoChartCurve)
open SatakeTheory.CoarseFunctor.Presentation (restriction)

/-- Intersections of two open parts are open. -/
private theorem DerivedGeometry.ClassicalPrestack.IsOpenPart.and {k : Type u} [Field k]
    {X : ClassicalPrestack k} {U V : ObjectProperty X.obj} (hU : X.IsOpenPart U)
    (hV : X.IsOpenPart V) : X.IsOpenPart fun x ↦ U x ∧ V x := by
  simpa using ClassicalPrestack.isOpenPart_iInf (U := fun i ↦ cond i V U) (Bool.rec hU hV)

namespace HopfAlgebra.CellDatum

variable {k H Λ : Type u} {ι Y : Type*} [Field k] [CommRing H] [HopfAlgebra k H] [AddCommGroup Λ]
  [AddCommGroup Y] {D : CellDatum k H ι Λ Y} {b : D.P.Base} {n : b.support → ℕ}
  {V : ∀ i : b.support, D.FundamentalRep b i (n i)} {J : Set b.support} {l : Λ →+ ℤ}
  (hJ : ∀ j ∈ J, l (D.P.root j) < 0) (hJ' : ∀ j ∉ J, l (D.P.root j) = 0) {δ g : ℕ}
  {θ : b.support → ℤ}

include hJ hJ'

variable (V) in
/-- Under the Levi subgroup a representation is a sum of a line and a complement. -/
private theorem isComatrix_levi {j : b.support} (hj : j ∈ J) :
    FDComod.IsComatrix (k := k) (fun _ _ : Fin 1 ↦
      Ideal.Quotient.mk (fixedIdeal (innerAction D.torus) l) ((V j).c 0 0)) ∧
    FDComod.IsComatrix (k := k) (fun _ _ : Fin 1 ↦
      Ideal.Quotient.mk (fixedIdeal (innerAction D.torus) l) (antipode k ((V j).c 0 0))) ∧
    FDComod.IsComatrix (k := k) fun p q : Fin (n j) ↦
      Ideal.Quotient.mk (fixedIdeal (innerAction D.torus) l) ((V j).c p.succ q.succ) := by
  have hc := isComatrix_comp (Bialgebra.Quotient.mkBialgHom (R := k)
    (fixedIdeal (innerAction D.torus) l)) (V j).isComatrix
  have h (p : Fin (n j)) := ((V j).mk_fixed_eq_zero (fun i hi ↦ (em (⟨i, hi⟩ ∈ J)).elim
    (fun h ↦ (hJ _ h).le) fun h ↦ (hJ' _ h).le) j.2 (hJ j hj) p).1
  exact ⟨hc.zero_zero h, (hc.zero_zero h).transpose_antipode, hc.succ_succ h⟩

/-- Members of a family of bundles have the type of the family. -/
theorem HasLeviType.of_hom {C : TwoChartCurve k} {R R' : Type u} [CommRing R] [Algebra k R]
    [CommRing R'] [Algebra k R'] {W : TwoChartTorsor (H ⧸ fixedIdeal (innerAction D.torus) l) C R}
    (hW : HasLeviType V J δ g θ W) {f : R →ₐ[k] R'}
    {W' : TwoChartTorsor (H ⧸ fixedIdeal (innerAction D.torus) l) C R'}
    (h : TwoChartTorsor.Hom f W W') : HasLeviType V J δ g θ W' where
  line_le j hj := (hW.line_le j hj).of_hom (isComatrix_levi V hJ hJ' hj).1 _ h
  le_line j hj := (hW.le_line j hj).of_hom (isComatrix_levi V hJ hJ' hj).2.1 _ h
  cohomology_le j hj := (hW.cohomology_le j hj).of_hom (isComatrix_levi V hJ hJ' hj).2.2 _ h

variable [IsAlgClosed k] [Algebra.FiniteType k H] [Finite ι]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom] (C : TwoChartCover X.hom)

omit hJ hJ' [Finite ι] in
private theorem isOpenPart_levi {m : ℕ} {c : Fin m → Fin m → H ⧸ fixedIdeal (innerAction D.torus) l}
    (hc : FDComod.IsComatrix (k := k) c) (q : ℤ) (r : ℕ) :
    (bunStack X (leviGroup (innerAction D.torus) l)).IsOpenPart
      fun e : BunPoint X (leviGroup (innerAction D.torus) l) ↦
        (restriction C e).family.CohomologyLE c q r :=
  isOpenPart_cohomologyLE hc q r C

variable (V) in
/-- **The type of a bundle is an open condition.** -/
theorem isOpenPart_hasLeviType :
    (bunStack X (leviGroup (innerAction D.torus) l)).IsOpenPart
      fun e : BunPoint X (leviGroup (innerAction D.torus) l) ↦
        HasLeviType V J δ g θ (restriction C e).family := by
  have h₁ := ClassicalPrestack.isOpenPart_iInf fun j : J ↦ isOpenPart_levi C
    (isComatrix_levi V hJ hJ' j.2).1 ((θ j - 1) / δ) (g + ((θ j - 1) % δ).toNat)
  have h₂ := ClassicalPrestack.isOpenPart_iInf fun j : J ↦ isOpenPart_levi C
    (isComatrix_levi V hJ hJ' j.2).2.1 ((-θ j - 1) / δ) (g + ((-θ j - 1) % δ).toNat)
  have h₃ := ClassicalPrestack.isOpenPart_iInf fun j : J ↦ isOpenPart_levi C
    (isComatrix_levi V hJ hJ' j.2).2.2 ((θ j - 2) / δ) 0
  refine cast (congrArg _ (funext fun e ↦ propext ?_)) ((h₁.and h₂).and h₃)
  exact ⟨fun h ↦ ⟨fun j hj ↦ h.1.1 ⟨j, hj⟩, fun j hj ↦ h.1.2 ⟨j, hj⟩, fun j hj ↦ h.2 ⟨j, hj⟩⟩,
    fun h ↦ ⟨⟨fun j ↦ h.1 j j.2, fun j ↦ h.2 j j.2⟩, fun j ↦ h.3 j j.2⟩⟩

end HopfAlgebra.CellDatum

end
