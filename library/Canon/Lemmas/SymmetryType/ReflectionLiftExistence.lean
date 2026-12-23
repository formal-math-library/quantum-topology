import Canon.AlgebraicTopology.TQFT.SymmetryType.ReflectionLift
import Canon.AlgebraicTopology.Spectrum.Orthogonal.Basic
import Canon.Lemmas.StableHomotopy.PlaneLift
import Canon.Lemmas.WittenVolume.MatrixAverage
import Mathlib.Analysis.Matrix.Order

/-!
# The lift of the reflection exists

The three rotations behind the lift of the reflection have lifts that commute with the internal
symmetries, since a compact linear group over `SO(n + 3)` contains the one-parameter groups
perpendicular to the kernel of its homomorphism to `O(n + 3)`. So each stabilization of a symmetry
type determines its lift of the reflection.

## Main definitions

* `SymmetryType.Stabilization.reflectionLift T`: the lift of the reflection of a stabilization.

## Main statements

* `SymmetryType.Stabilization.exists_orthogonal_faithful`: each group of a stabilization has a
  faithful orthogonal representation.
* `SymmetryType.Stabilization.exists_planeLifts_reflection`: the three central lifts.
-/

open Matrix MeasureTheory SymmetryType.PlaneLift
open scoped ComplexOrder MatrixOrder

namespace SymmetryType.Stabilization

variable {m : ℕ} {H : Type} [Group H] [TopologicalSpace H] {S : SymmetryType (m + 1) H}
  (T : S.Stabilization)

/-- The group `H_{n+k}` has a faithful continuous orthogonal representation: it preserves a
positive definite form `Sᴴ S` of its faithful complex representation, which `S` makes unitary. -/
theorem exists_orthogonal_faithful (k : ℕ) :
    ∃ (M : ℕ) (φ : T.group k →* orthogonalGroup (Fin M) ℝ),
      Continuous φ ∧ Function.Injective φ := by
  have := T.compactSpace k
  have := T.isTopologicalGroup k
  let : MeasurableSpace (T.group k) := borel _
  have : BorelSpace (T.group k) := ⟨rfl⟩
  obtain ⟨N, f, hf, hfi⟩ := T.exists_faithful k
  let π : T.group k →* Matrix (Fin N) (Fin N) ℂ := (Units.coeHom _).comp f
  have hπ : Continuous π := Units.continuous_val.comp hf
  let K : TopologicalSpace.PositiveCompacts (T.group k) := ⊤
  have : IsProbabilityMeasure (Measure.haarMeasure K) := ⟨Measure.haarMeasure_self⟩
  have : IsProbabilityMeasure (Measure.haarMeasure K).inv := ⟨by simp⟩
  obtain ⟨P, hP, hinv⟩ := WittenVolume.exists_invariant_form (Measure.haarMeasure K).inv hπ
  obtain ⟨S, rfl⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hP.posSemidef.nonneg
  have hS : IsUnit S.det := isUnit_of_mul_isUnit_right
    (by rw [← det_mul]; exact (Matrix.isUnit_iff_isUnit_det _).mp hP.isUnit)
  have hST : S * S⁻¹ = 1 := mul_nonsing_inv S hS
  have hTS : S⁻¹ * S = 1 := nonsing_inv_mul S hS
  have hmem : ∀ g, S * π g * S⁻¹ ∈ unitaryGroup (Fin N) ℂ := fun g => by
    rw [mem_unitaryGroup_iff', star_eq_conjTranspose, conjTranspose_mul, conjTranspose_mul]
    calc (S⁻¹)ᴴ * ((π g)ᴴ * Sᴴ) * (S * π g * S⁻¹)
        = (S⁻¹)ᴴ * ((π g)ᴴ * (star S * S) * π g) * S⁻¹ := by
          simp only [star_eq_conjTranspose, mul_assoc]
      _ = (S * S⁻¹)ᴴ * (S * S⁻¹) := by
          rw [hinv]
          simp only [star_eq_conjTranspose, conjTranspose_mul, mul_assoc]
      _ = 1 := by rw [hST, conjTranspose_one, one_mul]
  let u : T.group k →* unitaryGroup (Fin N) ℂ :=
    { toFun := fun g => ⟨S * π g * S⁻¹, hmem g⟩
      map_one' := Subtype.ext (by simp [hST])
      map_mul' := fun g h => Subtype.ext (by
        show S * π (g * h) * S⁻¹ = S * π g * S⁻¹ * (S * π h * S⁻¹)
        simp only [map_mul, mul_assoc, ← mul_assoc S⁻¹ S, hTS, one_mul]) }
  refine ⟨N * 2, (OrthogonalSpectrum.realifyHom N).comp u, Continuous.subtype_mk
    ((OrthogonalSpectrum.realifyMatrix N).toLinearMap.continuous_of_finiteDimensional.comp
      ((continuous_const.mul hπ).mul continuous_const)) _, fun g h e => hfi (Units.ext ?_)⟩
  have e' : S * π g * S⁻¹ = S * π h * S⁻¹ :=
    (Matrix.reindexAlgEquiv ℝ ℝ finProdFinEquiv).injective.comp
      ((Matrix.compAlgEquiv (Fin N) (Fin 2) ℝ ℝ).injective.comp
        (Matrix.map_injective (Algebra.leftMulMatrix_injective Complex.basisOneI)))
      (congrArg Subtype.val e)
  simpa [mul_assoc, hTS, ← mul_assoc S⁻¹ S, π] using congrArg (fun A => S⁻¹ * A * S) e'

/-- The quarter turn, the half turn and the double transposition of the coordinates
`e, a₁, a₂, a₃` have lifts in `H_{n+3}` that centralise the internal symmetries. -/
theorem exists_planeLifts_reflection :
    ∃ x y p : T.group 3,
      ((T.ρ 3 x : Matrix (Fin (m + 1 + 3)) (Fin (m + 1 + 3)) ℝ) = quarterTurn m ∧
        (T.ρ 3 y : Matrix (Fin (m + 1 + 3)) (Fin (m + 1 + 3)) ℝ) = halfTurn m ∧
        (T.ρ 3 p : Matrix (Fin (m + 1 + 3)) (Fin (m + 1 + 3)) ℝ) = planeSwap m) ∧
      (T.ρ 3).CentralisesKer x ∧ (T.ρ 3).CentralisesKer y ∧ (T.ρ 3).CentralisesKer p := by
  have := T.compactSpace 3
  have := T.isTopologicalGroup 3
  obtain ⟨M, φ, hφ, hφi⟩ := T.exists_orthogonal_faithful 3
  have : T2Space (T.group 3) := T2Space.of_injective_continuous hφi hφ
  obtain ⟨F, -, hρ, -, hconj⟩ := exists_planeLifts hφ (T.continuous_ρ 3) hφi fun A hA => by
    obtain ⟨g, hg⟩ := T.specialOrthogonal_le 3 A.1
      (Matrix.mem_specialOrthogonalGroup_iff.2 ⟨A.2, hA⟩)
    exact ⟨g, Subtype.ext hg⟩
  have hc : ∀ (i j : Fin (m + 1 + 3)) (θ : ℝ), (T.ρ 3).CentralisesKer (F i j θ) :=
    fun i j θ z hz => (mul_inv_eq_iff_eq_mul.1 (hconj z i j i j θ (by simp [hz]))).symm
  let c := splittingCoord m
  have hne : ∀ {a b : Fin 4}, a ≠ b → c a ≠ c b := fun h e =>
    h (Fin.ext (by simpa [c, splittingCoord] using congrArg Fin.val e))
  -- the turns by `π / 2` and `π` are signed permutations of the coordinates
  have quarter : ∀ {i j : Fin (m + 1 + 3)}, i ≠ j → planeTurn i j (Real.pi / 2) =
      signedPerm (Equiv.swap i j) fun x => if x = j then -1 else 1 := by
    intro i j h
    refine Matrix.ext_of_mulVec_single fun k => funext fun r => ?_
    rcases eq_or_ne k i with rfl | hi
    · simp [planeTurn_mulVec_left h, signedPerm_apply, h, Pi.single_apply]
    rcases eq_or_ne k j with rfl | hj
    · rcases eq_or_ne r i with rfl | hr
      · simp [planeTurn_mulVec_right h, signedPerm_apply]
      · simp [planeTurn_mulVec_right h, signedPerm_apply, hr]
    · simp [planeTurn_mulVec_of_ne hi hj, signedPerm_apply, hj, Pi.single_apply,
        Equiv.swap_apply_of_ne_of_ne hi hj]
  have half : ∀ {i j : Fin (m + 1 + 3)}, i ≠ j → planeTurn i j Real.pi =
      signedPerm 1 fun x => if x = i ∨ x = j then -1 else 1 := by
    intro i j h
    refine Matrix.ext_of_mulVec_single fun k => funext fun r => ?_
    rcases eq_or_ne k i with rfl | hi
    · rcases eq_or_ne r k with rfl | hr
      · simp [planeTurn_mulVec_left h, signedPerm_apply]
      · simp [planeTurn_mulVec_left h, signedPerm_apply, hr]
    rcases eq_or_ne k j with rfl | hj
    · rcases eq_or_ne r k with rfl | hr
      · simp [planeTurn_mulVec_right h, signedPerm_apply]
      · simp [planeTurn_mulVec_right h, signedPerm_apply, hr]
    · simp [planeTurn_mulVec_of_ne hi hj, signedPerm_apply, hi, hj, Pi.single_apply]
  refine ⟨F (c 0) (c 1) (Real.pi / 2), F (c 1) (c 2) Real.pi,
    F (c 0) (c 2) (Real.pi / 2) * F (c 1) (c 3) (Real.pi / 2) * F (c 2) (c 3) Real.pi,
    ⟨?_, ?_, ?_⟩, hc _ _ _, hc _ _ _, ((hc _ _ _).mul (hc _ _ _)).mul (hc _ _ _)⟩
  · rw [hρ _ _ _ (hne (by decide)), quarter (hne (by decide)), quarterTurn]
    congr 1
    funext x
    simp [c, splittingCoord, Fin.ext_iff]
  · rw [hρ _ _ _ (hne (by decide)), half (hne (by decide)), halfTurn]
    congr 1
    funext x
    simp [c, splittingCoord, Fin.ext_iff]
  · rw [map_mul, map_mul, Submonoid.coe_mul, Submonoid.coe_mul, hρ _ _ _ (hne (by decide)),
      hρ _ _ _ (hne (by decide)), hρ _ _ _ (hne (by decide)), quarter (hne (by decide)),
      quarter (hne (by decide)), half (hne (by decide)), signedPerm_mul, signedPerm_mul, mul_one,
      planeSwap]
    congr 1
    funext x
    simp only [c, splittingCoord, Equiv.Perm.coe_one, id_eq, Equiv.swap_apply_def, Fin.ext_iff,
      Pi.one_apply]
    split_ifs <;> simp_all

/-- The lift of the reflection of a stabilization, which has exactly one. -/
noncomputable def reflectionLift : T.ReflectionLift :=
  have : Nonempty T.ReflectionLift :=
    let ⟨x, y, p, ⟨hx, hy, hp⟩, cx, cy, cp⟩ := T.exists_planeLifts_reflection
    ⟨.ofLifts x y p hx hy hp cx cy cp⟩
  (nonempty_unique T.ReflectionLift).some.default

end SymmetryType.Stabilization
