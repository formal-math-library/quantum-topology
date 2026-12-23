/-
The numbers of a leg in both copies, for the data of a family.
-/
import Canon.Lemmas.MonopoleFloer.Levels.LegSigns
import Canon.Lemmas.MonopoleFloer.Levels.MovingCopies

/-!
# The numbers of a leg in both copies

The data of two families move along a path, together with limits and references.  The limits stand
beside strips, and on both copies they become complex linear.  If signs agree with complex ones,
then the numbers which compare them with the official signs at both ends of the path are known from
official operators which move along.

## Main results

* `FurtherProofs.InstantonKnot.AreCopiesSigns.agreeAlong_besidePath`: signs which agree with
  complex ones agree along each path of partners.
* `FurtherProofs.MonopoleKnot.DataPath.mul_eq_of_isCopiesRatio`: **the numbers of a leg in both
  copies**.
-/

open UniformSpace
open ContinuousLinearMap (adjoint)
open scoped Manifold ContDiff

noncomputable section

set_option maxSynthPendingDepth 3

namespace FurtherProofs.InstantonKnot

variable {H H' K K' : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [NormedAddCommGroup H'] [InnerProductSpace ℝ H'] [CompleteSpace H'] [NormedAddCommGroup K]
  [InnerProductSpace ℝ K] [NormedAddCommGroup K'] [InnerProductSpace ℝ K'] {W : Type*}
  [TopologicalSpace W] {S S' : W → Type*} [∀ w, NormedAddCommGroup (S w)]
  [∀ w, InnerProductSpace ℝ (S w)] [∀ w, CompleteSpace (S w)] [∀ w, NormedAddCommGroup (S' w)]
  [∀ w, InnerProductSpace ℝ (S' w)] [∀ w, CompleteSpace (S' w)] {A : ∀ w, S w ≃L[ℝ] K}
  {A' : ∀ w, S' w ≃L[ℝ] K'} {R : PathOperator H} {G : ∀ w, PathOperator (S w)}
  {R' : PathOperator H'} {G' : ∀ w, PathOperator (S' w)}
  {J C : ∀ w, Copies H (S w) H' (S' w) →L[ℝ] Copies H (S w) H' (S' w)}

/-- Complex structures on two copies along a map of parameters. -/
theorem AreCopiesStructures.comp (hJ : AreCopiesStructures A A' R G R' G' J C) {X : Type*}
    [TopologicalSpace X] {ℓ : X → W} (hℓ : Continuous ℓ) :
    AreCopiesStructures (fun v => A (ℓ v)) (fun v => A' (ℓ v)) R (fun v => G (ℓ v)) R'
      (fun v => G' (ℓ v)) (fun v => J (ℓ v)) fun v => C (ℓ v) :=
  ⟨fun v => hJ.1 (ℓ v), hJ.2.comp hℓ, hJ.3.comp hℓ⟩

/-- **Signs which agree with complex ones** agree along each path of partners. -/
theorem AreCopiesSigns.agreeAlong_besidePath {σ : ℝ} {hσ : σ * σ = 1} {f}
    (hf : AreCopiesSigns A A' hσ R G R' G' J C f) (hJ : AreCopiesStructures A A' R G R' G' J C)
    (hC : ∀ w, IsComplexFor (copiesGreen R (G w) R' (G' w)) (J w) (C w)) {ℓ : unitInterval → W}
    (hℓ : Continuous ℓ)
    {p : ∀ v, unitInterval → WithLp 2 (H × S (ℓ v)) →L[ℝ] WithLp 2 (H × S (ℓ v))}
    (hp : Continuous fun y : unitInterval × unitInterval =>
      (pairEquiv (.refl ℝ H) (A (ℓ y.1))).arrowCongr (pairEquiv (.refl ℝ H) (A (ℓ y.1)))
        (p y.1 y.2))
    {q : ∀ v, unitInterval → WithLp 2 (H' × S' (ℓ v)) →L[ℝ] WithLp 2 (H' × S' (ℓ v))}
    (hq : Continuous fun y : unitInterval × unitInterval =>
      (pairEquiv (.refl ℝ H') (A' (ℓ y.1))).arrowCongr (pairEquiv (.refl ℝ H') (A' (ℓ y.1)))
        (q y.1 y.2))
    (h : ∀ v, ArePartnerPaths (greenSum R (G (ℓ v))) (greenSum R' (G' (ℓ v))) (J (ℓ v)) (C (ℓ v))
      (p v) (q v)) :
    AgreeAlong (fun v => copiesEquiv H H' (A (ℓ v)) (A' (ℓ v))) σ
      (fun v => copiesGreen R (G (ℓ v)) R' (G' (ℓ v))) (fun v => termSum (p v 0) (q v 0))
      (f (ℓ 0) (besidePath (J (ℓ 0)) (C (ℓ 0)) (p 0) (q 0)))
      (f (ℓ 1) (besidePath (J (ℓ 1)) (C (ℓ 1)) (p 1) (q 1))) :=
  AreLinearSignsOver.agreeAlong (S := fun w => Copies H (S w) H' (S' w))
    (A := fun w => copiesEquiv H H' (A w) (A' w)) (R := fun w => copiesGreen R (G w) R' (G' w))
    (x := fun v => besidePath (J (ℓ v)) (C (ℓ v)) (p v) (q v)) hf hℓ
    ((hJ.comp hℓ).continuous_besidePath hp hq) (fun v => (h v).isLinearPath (hC (ℓ v)))
    fun _ => besidePath_zero _ _

end FurtherProofs.InstantonKnot

namespace FurtherProofs.MonopoleKnot.DataPath

open InstantonKnot SliceDatum

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [CompactSpace Y] [T2Space Y] [ConnectedSpace Y] {V : Type}
  [NormedAddCommGroup V] [NormedSpace ℝ V] {P P' : DataPath Y V} {H H' : Type*}
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] [NormedAddCommGroup H']
  [InnerProductSpace ℝ H'] [CompleteSpace H'] {R : PathOperator H} {R' : PathOperator H'}
  {a : H →L[ℝ] H} {a' : H' →L[ℝ] H'}

/-- **The numbers of a leg in both copies.**  The signs `f₀` and `f₁` agree along the leg, and the
numbers `F₀` and `F₁` compare them with the official signs `τ₀`, `τ₀'` and `τ₁`, `τ₁'` at its ends.
The official operators `T` and `T'` move along the leg. -/
theorem mul_eq_of_isCopiesRatio {s : unitInterval → V} (hs : Continuous s)
    {r x : ∀ v, (P.datum (s v)).Limit} {r' x' : ∀ v, (P'.datum (s v)).Limit}
    (hr : P.IsMovingLimit s r) (hx : P.IsMovingLimit s x) (hr' : P'.IsMovingLimit s r')
    (hx' : P'.IsMovingLimit s x') (hrs : ∀ v, (r v).term.toLinearMap.IsSymmetric)
    (hxs : ∀ v, (x v).term.toLinearMap.IsSymmetric)
    (hrs' : ∀ v, (r' v).term.toLinearMap.IsSymmetric)
    (hxs' : ∀ v, (x' v).term.toLinearMap.IsSymmetric) {m n m' n' : ℕ} {T T'}
    (hT : P.IsMovingOperator s r x (m := m) (n := n) T)
    (hT' : P'.IsMovingOperator s r' x' (m := m') (n := n') T') (hR : IsGreen R) (hR' : IsGreen R')
    (ha : (greenOperator R (.const ℝ a)).IsInvertible)
    (ha' : (greenOperator R' (.const ℝ a')).IsInvertible) {f₀ f₁}
    (hf : AgreeAlong (fun v => copiesEquiv H H' (P.sliceChange (s v) 0) (P'.sliceChange (s v) 0)) 1
      (fun v => copiesGreen R (-(P.datum (s v)).green (r v).term) R'
        (-(P'.datum (s v)).green (r' v).term))
      (fun v => termSum (termSum a (adjoint ((r v).term - (x v).term)))
        (termSum a' (adjoint ((r' v).term - (x' v).term)))) f₀ f₁)
    {σ₁ σ₁'} (hσ₁ : Orients (greenHull 1 R 0 a) σ₁) (hσ₁' : Orients (greenHull 1 R' 0 a') σ₁')
    {τ₀ : (P.datum (s 0)).PathSigns} {τ₁ : (P.datum (s 1)).PathSigns}
    {τ₀' : (P'.datum (s 0)).PathSigns} {τ₁' : (P'.datum (s 1)).PathSigns} {F₀ F₁ : ℤ}
    (h₀ : IsCopiesRatio 1 R (oppositeOperator ((P.datum (s 0)).green (r 0).term)) R'
      (oppositeOperator ((P'.datum (s 0)).green (r' 0).term)) a ((r 0).term - (x 0).term) a'
      ((r' 0).term - (x' 0).term) σ₁ (oppositeSigns τ₀ (r 0) (x 0)) σ₁'
      (oppositeSigns τ₀' (r' 0) (x' 0)) f₀ F₀)
    (h₁ : IsCopiesRatio 1 R (oppositeOperator ((P.datum (s 1)).green (r 1).term)) R'
      (oppositeOperator ((P'.datum (s 1)).green (r' 1).term)) a ((r 1).term - (x 1).term) a'
      ((r' 1).term - (x' 1).term) σ₁ (oppositeSigns τ₁ (r 1) (x 1)) σ₁'
      (oppositeSigns τ₁' (r' 1) (x' 1)) f₁ F₁) :
    F₀ * F₁ = τ₀ (r 0) (x 0) (T 0) * τ₁ (r 1) (x 1) (T 1) *
      (τ₀' (r' 0) (x' 0) (T' 0) * τ₁' (r' 1) (x' 1) (T' 1)) := by
  have h1 := (hT.isLeg hs hr hx hrs hxs).mul_eq (hT'.isLeg hs hr' hx' hrs' hxs') (one_mul 1) hR hR'
    ha ha' hf hσ₁ hσ₁' h₀ h₁
  refine h1.trans (congrArg₂ (· * ·) (congrArg₂ (· * ·) ?_ ?_) (congrArg₂ (· * ·) ?_ ?_)) <;>
    exact oppositeSigns_backwardBorder _ _ _ _

end FurtherProofs.MonopoleKnot.DataPath
