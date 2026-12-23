import Canon.Other.Proofs.Lemmas.FiniteType.Circle.ChordSeries
import Canon.Other.Proofs.Lemmas.FiniteType.Kontsevich.HumpConvergence
import Canon.Other.Proofs.Lemmas.FiniteType.Kontsevich.RoundCircle
import Canon.Other.Proofs.Lemmas.FiniteType.Kontsevich.ZeroFramedFinal
import Canon.Other.Proofs.Lemmas.FiniteType.KZ.DrinfeldSeries
import Canon.Other.Proofs.Lemmas.FiniteType.Strut.Chord
import Canon.Other.Proofs.Lemmas.FiniteType.Wheeling.WheelsUniqueness
import Canon.Other.Proofs.Lemmas.FiniteType.Zigzag.Value
import Canon.Other.Proofs.Lemmas.Knot.ConnectedSumExists
import Canon.Other.Proofs.Lemmas.Knot.Satellite.DiscShrink

/-!
# The integral of the unknot

The framed integral of the unknot with framing zero, from the value of the hump on: it is the
deframed inverse of that value, and the doubling equation identifies it with the symmetrised wheels
element.
-/

noncomputable section

namespace Canon.Kontsevich

open Real

/-- The vertical round circle is an unknot. -/
theorem isUnknot_roundKnot : roundKnot.1.IsUnknot :=
  Knot.isUnknot_of_affine (p := 0)
    (A := LinearMap.toContinuousLinearMap
      { toFun := fun v : EuclideanSpace ℝ (Fin 2) =>
          (!₂[v 0, 0, v 1] : EuclideanSpace ℝ (Fin 3))
        map_add' := fun u v => by ext j; fin_cases j <;> simp
        map_smul' := fun c v => by ext j; fin_cases j <;> simp })
    (fun u v h => by
      ext j
      fin_cases j
      · simpa using congrArg (fun p : EuclideanSpace ℝ (Fin 3) => p 0) h
      · simpa using congrArg (fun p : EuclideanSpace ℝ (Fin 3) => p 2) h)
    fun t => by ext j; fin_cases j <;> simp [roundKnot, Knot.curve, Knot.ofCurve, Knot.discEdge]

end Canon.Kontsevich

namespace Canon.FiniteType

open JacobiDiagram JacobiSpace Kontsevich Finset
open UnframedCircleSeries (mk component)

variable {R : Type*} [CommRing R]

/-- If `x * y = 1` and `y` starts with the empty diagram, so does `x`. -/
theorem component_zero_of_mul_eq_one {x y : UnframedCircleSeries R} (h : x * y = 1)
    (hy : component R 0 y = ChordSpace.circleOne) : component R 0 x = ChordSpace.circleOne := by
  have hy' : GradedCompletion.component 0 y = (1 : UnframedCircleSum R) := by
    rw [← UnframedCircleSeries.lof_component, hy]; rfl
  have hx : GradedCompletion.component 0 x = (1 : UnframedCircleSum R) := by
    have e := congrArg (GradedCompletion.component 0) h
    simpa [GradedCompletion.component_mul, GradedCompletion.component_one, hy'] using e
  rw [component, LinearMap.comp_apply, hx]
  exact DirectSum.component.lof_self R (M := UnframedCircleSpace R) 0 ChordSpace.circleOne

/-- The wheels formula, from the invariance of the final integral, the value of the hump, the
doubling equation and the wheeling theorem. -/
theorem wheelsFormula_of
    (hinv : ∀ (K K' : Knot) (I I' : UnframedCircleSeries ℂ), K.type = K'.type →
      K.IsFinalKontsevichIntegral I → K'.IsFinalKontsevichIntegral I' → I = I')
    (hhump : hump.IsKontsevichIntegral fun m => component ℂ m (zigzagValue kzSeries))
    {Ψ : ClosedJacobiSpace ℂ Skeleton.circle →ₗ[ℂ] ClosedJacobiSpace ℂ Skeleton.circle}
    (hΨ : ∀ v : OpenJacobiSpace ℂ Unit,
      Ψ (chi ℂ v) = chi ℂ (OpenJacobiSpace.legScale (fun _ : Unit => (2 : ℂ)) v))
    (hdouble : ∀ J : UnframedCircleSeries ℂ, J * zigzagValue kzSeries = 1 → ∀ n,
      Ψ (closingEquiv ℂ (∑ q ∈ antidiagonal n,
        FramedChordSpace.toClosedJacobiSpace ℂ
            (FramedChordSpace.closeUpEquiv.symm (ChordSpace.deframe (component ℂ q.1 J))) *
          dividedPow ℂ q.2 (algebraMap ℚ ℂ (1 / 4) • FramedChordSpace.toClosedJacobiSpace ℂ
            (FramedChordSpace.closeUpEquiv.symm
              (FramedChordSpace.ofDiagram ℂ ChordDiagram.theta))))) =
      closingEquiv ℂ (∑ q ∈ antidiagonal n,
        FramedChordSpace.toClosedJacobiSpace ℂ
            (FramedChordSpace.closeUpEquiv.symm (ChordSpace.deframe (component ℂ q.1 J))) *
          dividedPow ℂ q.2 (FramedChordSpace.toClosedJacobiSpace ℂ
            (FramedChordSpace.closeUpEquiv.symm
              (FramedChordSpace.ofDiagram ℂ ChordDiagram.theta)))))
    (hmod : ∀ (b : OpenJacobiSpace ℂ Unit) (u : OpenJacobiSpace ℂ (Fin 2)),
      ∃ v, mixedSymmetrization ℂ (finSuccEquiv 1)
        ((linkRelations ℂ).mkQ
          (wheelingMap ℂ 0 (OpenJacobiSpace.mapColour ℂ (fun _ => (0 : Fin 2)) b * u))) =
        connectedSumAction ℂ (chi ℂ (wheelingMap ℂ () b)) v)
    (hbij : Function.Bijective fun v : OpenJacobiSpace ℂ Unit => chi ℂ (wheelingMap ℂ () v))
    (hone : chi ℂ (wheelingMap ℂ () 1) = closingEquiv ℂ 1)
    (hmul : ∀ a b : OpenJacobiSpace ℂ Unit, chi ℂ (wheelingMap ℂ () (a * b)) =
      connectedSum ℂ (chi ℂ (wheelingMap ℂ () a)) (chi ℂ (wheelingMap ℂ () b))) :
    (∃ (K : Knot) (J : CircleChordSeries ℂ), K.1.IsUnknot ∧ K.IsZeroFramedFinalKontsevichIntegral J)
        ∧
      ∀ (K : Knot) (J : CircleChordSeries ℂ), K.1.IsUnknot → K.IsZeroFramedFinalKontsevichIntegral J
          →
        ∀ n : ℕ, FramedChordSpace.toClosedJacobiSpace ℂ (CircleChordSeries.component ℂ n J) =
          chi ℂ (GradedCompletion.component n (wheelsElement ℂ)) := by
  have hz : mk (fun m => component ℂ m (zigzagValue kzSeries)) = zigzagValue kzSeries :=
    UnframedCircleSeries.ext fun n => UnframedCircleSeries.component_mk _ n
  obtain ⟨u, hu⟩ := isUnit_mk_of_isKontsevichIntegral hhump
  rw [hz] at hu
  have hround : roundKnot.IsFinalKontsevichIntegral ↑u⁻¹ :=
    ⟨_, _, isKontsevichIntegral_roundKnot, hhump, by
      rw [hz, numCriticalPoints_roundKnot, mk_trivialSeries, ← hu]
      simp⟩
  refine ⟨⟨roundKnot, CircleChordSeries.mk fun n => ChordSpace.deframe (component ℂ n ↑u⁻¹),
    isUnknot_roundKnot, Knot.isZeroFramedFinalKontsevichIntegral_iff.2
      ⟨_, hround, fun n => CircleChordSeries.component_mk _ n⟩⟩,
    fun K J hK hKJ n => ?_⟩
  obtain ⟨I, hI, hJ⟩ := Knot.isZeroFramedFinalKontsevichIntegral_iff.1 hKJ
  obtain rfl : I = ↑u⁻¹ := hinv K roundKnot I _ ((Knot.type_eq_iff.2
    (Knot.isIsotopic_circle_of_isUnknot hK)).trans (Knot.type_eq_iff.2
      (Knot.isIsotopic_circle_of_isUnknot isUnknot_roundKnot)).symm) hI hround
  have hIz : (↑u⁻¹ : UnframedCircleSeries ℂ) * zigzagValue kzSeries = 1 := by
    rw [← hu, Units.inv_mul]
  have h0 : component ℂ 0 (↑u⁻¹ : UnframedCircleSeries ℂ) = ChordSpace.circleOne :=
    component_zero_of_mul_eq_one hIz
      ((isKontsevichIntegral_apply_zero hhump).trans ofDiagram_noChords)
  have key := closingEquiv_eq_chi_wheelsElement hmod hbij hone hmul hΨ
    chi_wheelingMap_strutClass
    (x := fun i => FramedChordSpace.toClosedJacobiSpace ℂ
      (FramedChordSpace.closeUpEquiv.symm (ChordSpace.deframe (component ℂ i ↑u⁻¹))))
    (by rw [h0, deframe_circleOne, FramedChordSpace.circleOne, LinearEquiv.symm_apply_apply,
      FramedChordSpace.toClosedJacobiSpace_one])
    (fun i hi => pointFreePart_toClosedJacobiSpace hi _) (hdouble _ hIz) n
  rw [hJ n, ← key, ← FramedChordSpace.toClosedJacobiSpace_closeUpEquiv,
    LinearEquiv.apply_symm_apply]

end Canon.FiniteType
