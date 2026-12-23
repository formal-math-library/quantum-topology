/-
Linearised monopole equations on two four-manifolds that are identified.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Sobolev.WholeIdentification
import Canon.Lemmas.FurtherProofs.MonopoleKnot.LongNeck.Equation

/-!
# Linearised equations on manifolds that are identified

If two four-manifolds with spin-c structures are identified, then the linearised equations with
conditions are the same operators.

## Main definition

* `FurtherProofs.MonopoleKnot.SpincBundle.identifiedOperator`: an operator on the other manifold.

## Main result

* `FurtherProofs.MonopoleKnot.SpincBundle.isLinearization_identifiedOperator`
-/

open Manifold MeasureTheory Set
open scoped ContDiff Manifold

noncomputable section

namespace FurtherProofs.MonopoleKnot

open InstantonKnot

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] [BoundarylessManifold I M] [SigmaCompactSpace M] [T2Space M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
  {I' : ModelWithCorners ℝ E' H'} {N : Type*} [TopologicalSpace N] [ChartedSpace H' N]
  [IsManifold I' ∞ N] [MeasurableSpace N] [BorelSpace N] [BoundarylessManifold I' N]
  [SigmaCompactSpace N] [T2Space N] {T : MetricFrame I M 4} {T' : MetricFrame I' N 4}
  {j : OpenPartialHomeomorph N M}

/-- Smooth sections of class `L²_1` on the two manifolds. -/
private theorem exists_jetEquiv_eq {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] {F : MetricBundle T V} {F' : MetricBundle T' V}
    (h : F'.IsIdentification F j) (hs : j.source = univ) (ht : j.target = univ) {J' : F'.jets}
    {w' : N → V} (hJ' : F'.IsJet J'.1 w') :
    ∃ (J : F.jets) (w : M → V), F.IsJet J.1 w ∧ w ∘ j = w' ∧ h.jetEquiv hs ht J = J' := by
  have h1 := h.symm.isJet_jetEquiv ht hs hJ'
  have h2 : (w' ∘ j.symm) ∘ j = w' := funext fun x => congrArg w' (j.left_inv (hs ▸ mem_univ x))
  have h3 := h.isJet_jetEquiv hs ht h1
  rw [h2] at h3
  exact ⟨_, _, h1, h2, Subtype.ext (h3.eq hJ')⟩

namespace SpincBundle

variable {S : SpincBundle T} {S' : SpincBundle T'} (hp : S'.plus.IsIdentification S.plus j)
  (hs : j.source = univ) (ht : j.target = univ) {Λ Φ : Type*} [NormedAddCommGroup Λ]
  [NormedSpace ℝ Λ] [NormedAddCommGroup Φ] [NormedSpace ℝ Φ]

/-- An operator between sections and conditions, on the other manifold. -/
def identifiedOperator (K : Λ × S.pairs.jets →L[ℝ] Lp PairSpace 2 T.volume × Φ) :
    Λ × S'.pairs.jets →L[ℝ] Lp PairSpace 2 T'.volume × Φ :=
  ((ContinuousLinearEquiv.refl ℝ Λ).prodCongr
    ((isIdentification_pairs hp).jetEquiv hs ht).toContinuousLinearEquiv).arrowCongr
      ((hp.toIsIdentification.lpEquiv PairSpace hs ht).toContinuousLinearEquiv.prodCongr
        (.refl ℝ Φ)) K

/-- The values of the operator on the other manifold. -/
theorem identifiedOperator_jetEquiv (K : Λ × S.pairs.jets →L[ℝ] Lp PairSpace 2 T.volume × Φ)
    (l : Λ) (J : S.pairs.jets) :
    identifiedOperator hp hs ht K (l, (isIdentification_pairs hp).jetEquiv hs ht J) =
      (hp.toIsIdentification.lpEquiv PairSpace hs ht (K (l, J)).1, (K (l, J)).2) := by
  simp [identifiedOperator]

/-- **The linearised equations** are the same operator. -/
theorem isLinearization_identifiedOperator {P : Problem S.theory Λ Φ} {P' : Problem S'.theory Λ Φ}
    (hG : ∀ l x, (P.metric l).toFun (j x) = (P'.metric l).toFun x)
    (ht' : ∀ l v x, P'.term l (v ∘ j) x = P.term l v (j x))
    (hc : ∀ l v, P'.condition l (v ∘ j) = P.condition l v) {l : Λ} {u : M → PairSpace}
    (hu : S.pairs.IsSmooth u) {K : Λ × S.pairs.jets →L[ℝ] Lp PairSpace 2 T.volume × Φ}
    (hK : P.IsLinearization (l, u) K) :
    P'.IsLinearization (l, u ∘ j) (identifiedOperator hp hs ht K) := by
  intro m J' w' hJ'
  have hx (x : N) : x ∈ j.source := hs ▸ mem_univ x
  obtain ⟨J, w, hJ, rfl, rfl⟩ := exists_jetEquiv_eq (isIdentification_pairs hp) hs ht hJ'
  have h1 (s : ℝ) (x : N) : P'.sliceEquation (l, u ∘ j) (s • (m, w ∘ j)) x =
      P.sliceEquation (l, u) (s • (m, w)) (j x) := by
    have h1 := theory_equation_comp hp (hx x) (G := P.metric (l + s • m))
      (G' := P'.metric (l + s • m)) (.of_forall fun y => hG _ y)
        (hu.add (hJ.isSmooth.const_smul s))
    have h2 := theory_fixing_comp hp (hx x) (G := P.metric l) (G' := P'.metric l)
      (.of_forall fun y => hG _ y) u (hJ.isSmooth.const_smul s)
    exact congrArg₂ (· + ·) (congrArg₂ (· + ·) h1 (ht' _ (u + s • w) x)) h2
  have h2 := identifiedOperator_jetEquiv hp hs ht K m J
  have h3 : (identifiedOperator hp hs ht K (m, (isIdentification_pairs hp).jetEquiv hs ht J)).1
      =ᵐ[T'.volume] (K (m, J)).1 ∘ j :=
    (congrArg Prod.fst h2) ▸ hp.toIsIdentification.coeFn_lpEquiv hs ht (K (m, J)).1
  refine ⟨?_, ?_⟩
  · filter_upwards [hp.toIsIdentification.ae_comp (hK m J w hJ).1, h3] with x h4 h5
    refine (congrArg (HasDerivAt _ · 0) h5).mpr ((h4 (hx x)).congr_of_eventuallyEq ?_)
    exact .of_forall fun s => h1 s x
  · refine (congrArg (HasDerivAt _ · 0) (congrArg Prod.snd h2)).mpr
      ((hK m J w hJ).2.congr_of_eventuallyEq (.of_forall fun s => ?_))
    exact hc _ (u + s • w)

end SpincBundle

end FurtherProofs.MonopoleKnot
