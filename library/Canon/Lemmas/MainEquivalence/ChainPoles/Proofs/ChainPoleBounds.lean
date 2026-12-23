import Canon.Lemmas.MainEquivalence.ChainPoles.Proofs.ColourLabels
import Canon.Lemmas.MainEquivalence.ChainPoles.Proofs.GeometricPoles
import Canon.Lemmas.MainEquivalence.ChainPoles.Proofs.LoopCoefficients
import Canon.Lemmas.MainEquivalence.ChainPoles.Proofs.PoleOrders
import Canon.Lemmas.MainEquivalence.ChainPoles.Proofs.StepMoves

/-!
# Bounds for the poles of a chain

A colour acts on a chain on a curve by a modification of its last bundle.  Near each point the moves
of the disc of the colour are the loops of the modification.  Bounds for the poles of these moves
thus bound those of the modification.

## Main results

* `MainEquivalence.hasPolesLE_of_hasMovesLE`: the bound.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry ClassicalLanglands LanglandsStatement LanglandsSpectral SSet
  LanglandsTheory LanglandsTheory.Hecke DerivedGeometry SatakeTheory.MainEquivalence
  SatakeTheory.ModuleFibre SatakeTheory.LocalHecke SatakeTheory.HeckeKernel

namespace MainEquivalence

/-- A chain is over the same algebra as its transport. -/
theorem isIso_stepParam_id {ρ σ : ModuleOperation.{u + 1}} {k : Type u} [Field k]
    {X : Over (Spec (CommRingCat.of k))} [IsProper X.hom] {G : Over (Spec (CommRingCat.of k))}
    [GrpObj G] (o : ρ ⟶ σ) (a : (curveFibre X G ρ).obj) :
    IsIso (stepParam (show (sliceTotal (curveTransport X G o) ((curveTransport X G o).obj a)).obj
      from ⟨a, 𝟙 _⟩)) := by
  have key (v : (curveFibre X G σ).obj) : IsIso (GlobalChain.Hom.map (𝟙 v : v ⟶ v).1) :=
    inferInstanceAs (IsIso (𝟙 v.1.algebra))
  have := key ((curveTransport X G o).obj a)
  exact IsIso.comp_isIso

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]

section Moves

variable [Algebra.FinitePresentation k H]
  (hL : leftFibrations (nerveMap (RootedChainPoint.toBase k H X)))
  {L : StackLine (bunStack X (hopfGroup k H))} {χ : RatioFamily.{u, u + 1} L} {hχ : IsDetRatio χ}
  (hG : leftFibrations (nerveMap (HeckeChain.toBase χ hχ))) {n s : ℕ} {e : Fin (n + 1) → Fin s}

/-- The points of a chain with two labels agree if and only if those of its disc do. -/
theorem labelPoint_labelsDiscChain_eq_iff (Y : (labelsActionFibre L e).obj) {i j : Fin (n + 1)} :
    labelPoint hL j ((labelsDiscChain hL hG n s).obj ((labelsChainColour hG e).obj Y)) =
        labelPoint hL i ((labelsDiscChain hL hG n s).obj ((labelsChainColour hG e).obj Y)) ↔
      Y.1.chain.points (labelAt ((forgetCurveRoots L _).obj Y) (e j)) =
        Y.1.chain.points (labelAt ((forgetCurveRoots L _).obj Y) (e i)) := by
  obtain ⟨f, h, hh, -, -, -, -, -, hp⟩ := exists_labelsCross hL hG Y
  have : IsIso (testHom (eqToHom h.symm)) :=
    inferInstanceAs (IsIso ((algSpec (CommRingCat.of k)).map (eqToHom h.symm).op))
  exact (cancel_epi (testHom (eqToHom h.symm))).symm.trans
    (iff_of_eq (congrArg₂ (· = ·) (hp j) (hp i)))

variable [IsAlgClosed k] [CharZero k] {K : Type u} [Field K] [Algebra k K] [IsAlgClosed K]
  {Y : (labelsActionFibre L e).obj} {ν : Fin (n + 1) → ℤ} {p : Fin s → ℤ} {m : ℕ}
  {c : Fin m → Fin m → H}
  {v : (curveFibre X (hopfGroup k H) (lastPart (mapOperation (colourAction.{u + 1} n e)))).obj}
  {y : (sliceTotal (curveTransport X (hopfGroup k H)
    (toLastPart (mapOperation (colourAction.{u + 1} n e)))) v).obj}

/-- The bound for chains over the algebra of the part. -/
theorem hasPolesLE_of_isIso_stepParam (hp : ∀ j, p j = ∑ i with e i = j, ν i)
    (hc : FDComod.IsComatrix (k := k) c) (h : ∀ a b, HasMovesLE hL ν (c a b)
      ((labelsDiscChain hL hG n s).obj ((labelsChainColour hG e).obj Y)))
    [IsIso (stepParam y)] (hy : y.1 = (forgetCurveRoots L _).obj Y)
    (f : (stepChain y).1.algebra ≅ CommAlgCat.of k K) :
    HasPolesLE (fun t ↦ p (stepLabel (reachedNode _) v t)) c
      (stepModification rfl (isLeastOverStart_reachedNode _).start_le y).off := by
  obtain ⟨_, g⟩ := y
  dsimp only at hy
  subst hy
  let y : (sliceTotal (curveTransport X (hopfGroup k H)
    (toLastPart (mapOperation (colourAction.{u + 1} n e)))) v).obj := ⟨_, g⟩
  have hA : IsField (stepChain y).1.algebra :=
    (CommAlgCat.algEquivOfIso f).toMulEquiv.isField (Field.toIsField K)
  refine hasPolesLE_of_isAlgClosed (P := stepBundle v) (A := (stepChain y).1.algebra)
    (M := stepModification rfl (isLeastOverStart_reachedNode _).start_le y) (φ := stepParam y) f
      rfl hc fun {F t l} hF hl a b m hm ↦ ?_
  obtain ⟨i, hi⟩ := exists_eq_stepLabel v t
  let q (j : Fin s) := (stepChain y).1.points (labelAt (stepChain y) j)
  have hq (t : StepLabel (reachedNode _) v) : testHom (stepParam y) ≫ stepPoints _ v t =
    q (stepLabel _ v t) := paramTuple_stepPoints y t
  have hi' : q (e i) = movedPoint (A := (stepChain y).1.algebra) F.point (stepParam y).hom :=
    (congrArg q hi).trans ((hq t).symm.trans (congrArg (_ ≫ ·) hF.symm))
  refine coeff_pointHom_eq_zero _ _ F.isCoordinate
    (h a b (isMoveNear_labelsDiscChain hL hG (y := y) rfl hA hl hi')) (hm.trans_eq (congrArg _ ?_))
  have h₁ : {j | stepPoints (reachedNode _) v j = stepPoints _ v t} =
      {j | q (stepLabel (reachedNode _) v j) = q (e i)} := by
    have : IsIso (testHom (stepParam y)) :=
      inferInstanceAs (IsIso ((algSpec (CommRingCat.of k)).map (stepParam y).op))
    refine Set.ext fun j ↦ ?_
    rw [Set.mem_ofPred_eq, Set.mem_ofPred_eq, hi, ← hq, ← hq, cancel_epi]
  exact (congrArg (fun S ↦ ∑ᶠ j ∈ S, p (stepLabel (reachedNode _) v j)) h₁).trans
    ((finsum_stepLabel_eq v hp q (q (e i))).trans (congrArg (fun S ↦ ∑ᶠ j ∈ S, ν j)
      (Set.ext fun j ↦ (labelPoint_labelsDiscChain_eq_iff hL hG Y).symm)))

end Moves

variable [Algebra.FiniteType k H] (hL : leftFibrations (nerveMap (RootedChainPoint.toBase k H X)))
  {L : StackLine (bunStack X (hopfGroup k H))} {χ : RatioFamily.{u, u + 1} L} {hχ : IsDetRatio χ}
  (hG : leftFibrations (nerveMap (HeckeChain.toBase χ hχ))) {n s : ℕ} {e : Fin (n + 1) → Fin s}
  [IsAlgClosed k] [CharZero k] {K : Type u} [Field K] [IsAlgClosed K]
  {Y : (labelsActionFibre L e).obj} {ν : Fin (n + 1) → ℤ} {p : Fin s → ℤ} {m : ℕ}
  {c : Fin m → Fin m → H}
  {v : (curveFibre X (hopfGroup k H) (lastPart (mapOperation (colourAction.{u + 1} n e)))).obj}
  {y : (sliceTotal (curveTransport X (hopfGroup k H)
    (toLastPart (mapOperation (colourAction.{u + 1} n e)))) v).obj}

/-- **The poles of the moves of a colour bound those of its modification** of a chain over an
algebraically closed field. -/
theorem hasPolesLE_of_hasMovesLE (f : (labelsActionFibre L e).p.obj Y ≃+* K)
    (hp : ∀ j, p j = ∑ i with e i = j, ν i) (hc : FDComod.IsComatrix (k := k) c)
    (h : ∀ a b, HasMovesLE hL ν (c a b)
      ((labelsDiscChain hL hG n s).obj ((labelsChainColour hG e).obj Y)))
    (hy : y.1 = (forgetCurveRoots L _).obj Y) :
    HasPolesLE (fun t ↦ p (stepLabel (reachedNode _) v t)) c
      (stepModification rfl (isLeastOverStart_reachedNode _).start_le y).off := by
  obtain ⟨_, g⟩ := y
  dsimp only at hy
  subst hy
  have := Algebra.FinitePresentation.of_finiteType.1 ‹Algebra.FiniteType k H›
  let := (f.toRingHom.comp (algebraMap k ((labelsActionFibre L e).p.obj Y))).toAlgebra
  let v₀ := (curveTransport X (hopfGroup k H)
    (toLastPart (mapOperation (colourAction.{u + 1} n e)))).obj ((forgetCurveRoots L _).obj Y)
  let y₀ : (sliceTotal (curveTransport X (hopfGroup k H)
    (toLastPart (mapOperation (colourAction.{u + 1} n e)))) v₀).obj := ⟨_, 𝟙 v₀⟩
  have : IsIso (stepParam y₀) := isIso_stepParam_id _ _
  let f₀ : (stepChain y₀).1.algebra ≅ CommAlgCat.of k K :=
    CommAlgCat.isoMk (AlgEquiv.ofRingEquiv (f := f) fun _ ↦ rfl)
  have h₀ := hasPolesLE_of_isIso_stepParam (y := y₀) hL hG hp hc h rfl f₀
  have key := hasPolesLE_stepModification rfl (isLeastOverStart_reachedNode _).start_le g y₀ hc h₀
  rwa [show g ≫ y₀.2 = g from Category.comp_id g] at key

end MainEquivalence

end
