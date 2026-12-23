/-
Linear operators on the functionals of boundary fields.
-/
import Canon.Lemmas.Supplements.BVBFV.OperatorGroup
import Canon.Lemmas.FieldTheoryResults.BVBFV.ChangeOfData

/-!
# Linear operators on functionals of boundary fields

A linear operator `T` on the functionals of boundary fields gives the operator `T ⊗ 1` on the
functionals of all fields.  The boundary operator is of this form, and the Laplacian of the residual
fields commutes with `T ⊗ 1` if `T` keeps degrees.

## Main definitions

* `Supplements.BVBFV.onFunctions`: a linear operator on functionals as one on all functions.
* `Supplements.BVBFV.residualEnd`: the operator `T ⊗ 1`.
* `Supplements.BVBFV.masterEnd`: the operator `ħ² Δ + Ω ⊗ 1`.

## Main results

* `Supplements.BVBFV.hasOrderSums_boundaryFunctionals`: the functionals have the sums of their
  sequences.
* `Supplements.BVBFV.residualEnd_mul`, `Supplements.BVBFV.residualEnd_realSeries`: products and
  series of operators.
* `Supplements.BVBFV.residualEnd_masterEnd`: conjugation of `ħ² Δ + Ω ⊗ 1`.
* `Supplements.BVBFV.masterOperator_eq_masterEnd`: the operator of the master equation.

This file contains lemmas and auxiliary definitions only.
-/

open scoped Manifold ContDiff

set_option maxSynthPendingDepth 3

noncomputable section

namespace Supplements.BVBFV

open _root_.BVBFV FieldTheoryResults.BVBFV StatementNotions.BVBFV QuantisationTheory.BVBFV

section Sums

variable {n : ℕ} {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin n)) N]
  [IsManifold (𝓡 n) ∞ N] {ι ρ : Type} {aPart : Set N} {deg : ρ → ℕ}
  {A : Type} [CommRing A] [Algebra ℝ A]

/-- The functionals on which boundary operators act have the sums of their sequences. -/
theorem hasOrderSums_boundaryFunctionals :
    HasOrderSums (boundaryFunctionals n N ι ρ aPart deg (PowerSeries A)) := by
  intro F hF
  refine ⟨⟨fun pre post i v v' => ?_, fun pre post i c v => ?_, fun pre post x y => ?_⟩,
    fun pre post inA u v i j q α => ?_⟩
  · exact (congrArg seqSum (funext fun m => (hF m).1.1 pre post i v v')).trans (map_add _ _ _)
  · refine (congrArg seqSum (funext fun m => (hF m).1.2.1 pre post i c v)).trans ?_
    exact (congrArg seqSum (funext fun m => Algebra.smul_def _ _)).trans
      ((map_smul seqSum (algebraMap ℝ (PowerSeries A) c) _).trans (Algebra.smul_def _ _).symm)
  · exact (congrArg seqSum (funext fun m => (hF m).1.2.2 pre post x y)).trans
      (map_smul seqSum (koszulSign (PowerSeries A) _ _) _)
  · exact (congrArg seqSum (funext fun m => (hF m).2 pre post inA u v i j q α)).trans
      (map_smul seqSum (koszulSign (PowerSeries A) _ _) _)

/-- A functional is one of them if its product with the vertex variable is. -/
theorem mem_boundaryFunctionals_of_X_smul
    {F : List (compositeSpace n N ι ρ aPart deg).Point → PowerSeries A}
    (h : (PowerSeries.X : PowerSeries A) • F ∈
      boundaryFunctionals n N ι ρ aPart deg (PowerSeries A)) :
    F ∈ boundaryFunctionals n N ι ρ aPart deg (PowerSeries A) := by
  refine ⟨⟨fun pre post i v v' => eq_of_X_mul_eq ?_, fun pre post i c v => eq_of_X_mul_eq ?_,
    fun pre post x y => eq_of_X_mul_eq ?_⟩,
    fun pre post inA u v i j q α => eq_of_X_mul_eq ?_⟩
  · exact (h.1.1 pre post i v v').trans (mul_add _ _ _).symm
  · exact (h.1.2.1 pre post i c v).trans (mul_smul_comm c _ _).symm
  · exact (h.1.2.2 pre post x y).trans (mul_left_comm _ _ _)
  · exact (h.2 pre post inA u v i j q α).trans (mul_left_comm _ _ _)

end Sums

variable {n : ℕ} {P : PolarisedManifold n} {ι ρ : Type} {deg : ρ → ℕ}

variable (P ι) in
/-- The functionals of boundary fields on which boundary operators act. -/
abbrev boundaryModule : Submodule StateRing
    (List (compositeSpace n P.N ι Empty P.aPart Empty.elim).Point → StateRing) :=
  boundaryFunctionals n P.N ι Empty P.aPart Empty.elim StateRing

/-- A linear operator on the functionals of boundary fields as an operator on all functions. -/
def onFunctions (T : Module.End StateRing (boundaryModule P ι)) :
    (List (compositeSpace n P.N ι Empty P.aPart Empty.elim).Point → StateRing) →
      List (compositeSpace n P.N ι Empty P.aPart Empty.elim).Point → StateRing :=
  Function.extend Subtype.val (fun F => (T F).1) 0

theorem onFunctions_coe (T : Module.End StateRing (boundaryModule P ι)) (F : boundaryModule P ι) :
    onFunctions T F.1 = (T F).1 :=
  Subtype.val_injective.extend_apply _ _ F

theorem onFunctions_of_mem (T : Module.End StateRing (boundaryModule P ι))
    {F : List (compositeSpace n P.N ι Empty P.aPart Empty.elim).Point → StateRing}
    (hF : F ∈ boundaryModule P ι) : onFunctions T F = (T ⟨F, hF⟩).1 :=
  onFunctions_coe T ⟨F, hF⟩

section

variable (T : Module.End StateRing (boundaryModule P ι))
  {F F' : List (compositeSpace n P.N ι Empty P.aPart Empty.elim).Point → StateRing}

theorem onFunctions_mem (hF : F ∈ boundaryModule P ι) : onFunctions T F ∈ boundaryModule P ι :=
  onFunctions_of_mem T hF ▸ (T ⟨F, hF⟩).2

theorem onFunctions_add (hF : F ∈ boundaryModule P ι) (hF' : F' ∈ boundaryModule P ι) :
    onFunctions T (F + F') = onFunctions T F + onFunctions T F' := by
  rw [onFunctions_of_mem T hF, onFunctions_of_mem T hF', onFunctions_of_mem T (add_mem hF hF')]
  exact congrArg Subtype.val (T.map_add ⟨F, hF⟩ ⟨F', hF'⟩)

theorem onFunctions_smul (z : StateRing) (hF : F ∈ boundaryModule P ι) :
    onFunctions T (z • F) = z • onFunctions T F := by
  rw [onFunctions_of_mem T hF, onFunctions_of_mem T (Submodule.smul_mem _ z hF)]
  exact congrArg Subtype.val (T.map_smul z ⟨F, hF⟩)

theorem onFunctions_smul_add (z : StateRing) (hF : F ∈ boundaryModule P ι)
    (hF' : F' ∈ boundaryModule P ι) :
    onFunctions T (z • F + F') = z • onFunctions T F + onFunctions T F' := by
  rw [onFunctions_add T (Submodule.smul_mem _ z hF) hF', onFunctions_smul T z hF]

end

/-- An operator that keeps the functionals and is linear on them. -/
theorem exists_end {u : (List (compositeSpace n P.N ι Empty P.aPart Empty.elim).Point → StateRing) →
      List (compositeSpace n P.N ι Empty P.aPart Empty.elim).Point → StateRing}
    (hm : ∀ F ∈ boundaryModule P ι, u F ∈ boundaryModule P ι)
    (hl : ∀ F ∈ boundaryModule P ι, ∀ F' ∈ boundaryModule P ι, ∀ z : StateRing,
      u (z • F + F') = z • u F + u F') :
    ∃ T : Module.End StateRing (boundaryModule P ι), ∀ F, (T F).1 = u F.1 := by
  have h0 : u 0 = 0 := by simpa using hl 0 (zero_mem _) 0 (zero_mem _) 1
  exact ⟨{
    toFun := fun F => ⟨u F, hm F F.2⟩
    map_add' := fun F F' => Subtype.ext (by simpa using hl F F.2 F' F'.2 1)
    map_smul' := fun z F => Subtype.ext (by simpa [h0] using hl F F.2 0 (zero_mem _) z) },
    fun F => rfl⟩

section Residual

variable [Fintype ρ]

theorem isFunctionalOperator_onFunctions (T : Module.End StateRing (boundaryModule P ι)) :
    IsFunctionalOperator (coordinateData P deg 0) (onFunctions T) where
  map_symmetric hF := onFunctions_mem T ⟨hF.1, hF.2⟩
  map_add hF hF' := onFunctions_add T ⟨hF.1, hF.2⟩ ⟨hF'.1, hF'.2⟩
  map_smul z _ hF := onFunctions_smul T z ⟨hF.1, hF.2⟩

/-- The operator `T ⊗ 1` keeps the functionals of all fields. -/
theorem onBoundaryFields_mem (T : Module.End StateRing (boundaryModule P ι))
    {F : List (compositeSpace n P.N ι ρ P.aPart deg).Point → StateRing}
    (hF : F ∈ boundaryFunctionals n P.N ι ρ P.aPart deg StateRing) :
    onBoundaryFields (onFunctions T) F ∈ boundaryFunctionals n P.N ι ρ P.aPart deg StateRing := by
  rw [onBoundaryFields_eq (P := P) 0 0]
  exact (isFunctionalOperator_onFunctions T).isSymmetricFunctional ⟨hF.1, hF.2⟩

/-- The operator `T ⊗ 1` on the functionals of all fields. -/
def residualEnd (T : Module.End StateRing (boundaryModule P ι)) :
    Module.End StateRing (boundaryFunctionals n P.N ι ρ P.aPart deg StateRing) where
  toFun F := ⟨onBoundaryFields (onFunctions T) F, onBoundaryFields_mem T F.2⟩
  map_add' F F' := Subtype.ext (by
    show onBoundaryFields _ (F.1 + F'.1) = onBoundaryFields _ F.1 + onBoundaryFields _ F'.1
    rw [onBoundaryFields_eq (P := P) 0 0, onBoundaryFields_eq (P := P) 0 0,
      onBoundaryFields_eq (P := P) 0 0]
    exact (isFunctionalOperator_onFunctions T).extendToResidual_add ⟨F.2.1, F.2.2⟩
      ⟨F'.2.1, F'.2.2⟩)
  map_smul' z F := Subtype.ext (by
    show onBoundaryFields _ (z • F.1) = z • onBoundaryFields _ F.1
    rw [onBoundaryFields_eq (P := P) 0 0, onBoundaryFields_eq (P := P) 0 0]
    exact (isFunctionalOperator_onFunctions T).extendToResidual_smul z ⟨F.2.1, F.2.2⟩)

variable (S T : Module.End StateRing (boundaryModule P ι))
  (F : boundaryFunctionals n P.N ι ρ P.aPart deg StateRing)

variable {T} in
theorem onBoundaryFields_eq_residualEnd
    {u : (List (compositeSpace n P.N ι Empty P.aPart Empty.elim).Point → StateRing) →
      List (compositeSpace n P.N ι Empty P.aPart Empty.elim).Point → StateRing}
    (h : ∀ F, (T F).1 = u F.1) : onBoundaryFields u F.1 = (residualEnd T F).1 :=
  onBoundaryFields_congr (fun F hF => by rw [onFunctions_of_mem T hF, h]) F.2

theorem residualEnd_one : residualEnd (1 : Module.End StateRing (boundaryModule P ι)) F = F :=
  Subtype.ext ((onBoundaryFields_congr (fun _ h => onFunctions_of_mem 1 h) F.2).trans
    (onBoundaryFields_id F.2.1))

theorem residualEnd_mul : residualEnd (S * T) F = residualEnd S (residualEnd T F) :=
  Subtype.ext ((onBoundaryFields_congr (fun G h => by
    rw [onFunctions_of_mem _ h, Function.comp_apply, onFunctions_of_mem T h, onFunctions_coe]
    rfl) F.2).trans (onBoundaryFields_onBoundaryFields (onFunctions T) (onFunctions S) F.1).symm)

variable {T}

/-- It keeps degrees if `T` does. -/
theorem hasDegree_residualEnd
    (hT : ∀ (F : boundaryModule P ι) m, HasDegree m F.1 → HasDegree m (T F).1) {m : ℤ}
    (hm : HasDegree m F.1) : HasDegree m (residualEnd T F).1 := by
  show HasDegree m (onBoundaryFields _ F.1)
  rw [onBoundaryFields_eq (P := P) 0 0]
  exact IsFunctionalOperator.hasDegree (G := coordinateData P deg 0) (fun hF k hk => by
    have h := hT ⟨_, hF.1, hF.2⟩ _ hk
    rwa [← onFunctions_coe] at h) ⟨F.2.1, F.2.2⟩ hm

/-- It commutes with the Laplacian of the residual fields if `T` keeps degrees. -/
theorem onBoundaryFields_coordinateLaplacian [Fintype ι]
    (hT : ∀ (F : boundaryModule P ι) m, HasDegree m F.1 → HasDegree m (T F).1) {m : ℤ}
    (hm : HasDegree m F.1) : onBoundaryFields (onFunctions T) (coordinateLaplacian F.1) =
      coordinateLaplacian (onBoundaryFields (onFunctions T) F.1) := by
  rw [onBoundaryFields_eq (P := P) 0 0, onBoundaryFields_eq (P := P) 0 0]
  exact (isFunctionalOperator_onFunctions T).extendToResidual_residualLaplacian
    (G := coordinateData P deg 0) (fun hF k hk => by
      have h := hT ⟨_, hF.1, hF.2⟩ _ hk
      rwa [← onFunctions_coe] at h) ⟨F.2.1, F.2.2⟩ hm

-- the matchers of the two definitions agree only by unfolding
set_option smartUnfolding false in
/-- The dependence of a functional on boundary fields. -/
theorem comp_mem_boundaryModule (l : List (compositeSpace n P.N ι ρ P.aPart deg).Point) :
    (fun b => F.1 (b.map ofBoundary ++ l.filter fun x => (toBoundary? x).isNone)) ∈
      boundaryModule P ι := by
  have h := isSymmetricFunctional_comp_withResidualTail (G := coordinateData P deg 0)
    ⟨F.2.1, F.2.2⟩ l
  exact ⟨h.1, h.2⟩

/-- The values of `T ⊗ 1` are values of `T` up to a sign. -/
theorem exists_residualEnd_apply (l : List (compositeSpace n P.N ι ρ P.aPart deg).Point) :
    ∃ (ε : ℤˣ) (G : boundaryModule P ι) (b : _), ∀ T : Module.End StateRing (boundaryModule P ι),
      (residualEnd T F).1 l = ((ε : ℤ) : StateRing) * (T G).1 b :=
  ⟨sortingSign (l.map fun x => ((compositeSpace n P.N ι ρ P.aPart deg).degree x.1,
      if (toBoundary? x).isSome then (0 : ℕ) else 1)), ⟨_, comp_mem_boundaryModule F l⟩,
    l.filterMap toBoundary?, fun T =>
      congrArg (_ * ·) (congrFun (onFunctions_of_mem T (comp_mem_boundaryModule F l)) _)⟩

variable (T) in
theorem residualEnd_neg : residualEnd (-T) F = -residualEnd T F :=
  Subtype.ext (funext fun l => by
    obtain ⟨ε, G, b, h⟩ := exists_residualEnd_apply F l
    rw [h, Submodule.coe_neg, Pi.neg_apply, h, ← mul_neg]
    rfl)

/-- It starts in order one if `T` does. -/
theorem X_dvd_residualEnd (hT : ∀ F l, PowerSeries.X ∣ ((T F).1 l : StateRing))
    (l : List (compositeSpace n P.N ι ρ P.aPart deg).Point) :
    PowerSeries.X ∣ ((residualEnd T F).1 l : StateRing) := by
  obtain ⟨ε, G, b, h⟩ := exists_residualEnd_apply F l
  exact h T ▸ (hT G b).mul_left _

/-- Series in `T ⊗ 1`. -/
theorem residualEnd_realSeries (T : Module.End StateRing (boundaryModule P ι))
    (f : PowerSeries ℝ) : residualEnd (realSeries hasOrderSums_boundaryFunctionals T f) F =
      realSeries hasOrderSums_boundaryFunctionals (residualEnd T) f F := by
  refine ext_coeff fun l k => ?_
  obtain ⟨ε, G, b, h⟩ := exists_residualEnd_apply F l
  have hp : ∀ i, (residualEnd T ^ i) F = residualEnd (T ^ i) F := fun i => by
    induction i with
    | zero => exact (residualEnd_one F).symm
    | succ i ih => rw [pow_succ', pow_succ', residualEnd_mul, ← ih]; rfl
  have hε : ∀ x : StateRing, ∀ k, PowerSeries.coeff k (((ε : ℤ) : StateRing) * x) =
      ((ε : ℤ) : LaurentPolynomial ℂ) * PowerSeries.coeff k x := fun x k => by
    rcases Int.units_eq_one_or ε with rfl | rfl <;> simp
  rw [h, hε, realSeries, realSeries, coeff_operatorSeries, coeff_operatorSeries, Finset.mul_sum]
  exact Finset.sum_congr rfl fun p _ => by rw [hp, h, hε, mul_left_comm]

section Change

variable [Fintype ι]

/-- The Laplacian of the residual fields. -/
def laplacianEnd :
    Module.End StateRing (boundaryFunctionals n P.N ι ρ P.aPart deg StateRing) where
  toFun F := ⟨coordinateLaplacian F.1, by
    have h := IsSymmetricFunctional.residualLaplacian (G := coordinateData P deg 0)
      ⟨F.2.1, F.2.2⟩
    exact ⟨h.1, h.2⟩⟩
  map_add' F F' := Subtype.ext (funext fun l => by
    simp [coordinateLaplacian, mul_add, Finset.sum_add_distrib])
  map_smul' z F := Subtype.ext (funext fun l => by
    simp [coordinateLaplacian, Finset.mul_sum, mul_left_comm])

/-- The operator `ħ² Δ + Ω ⊗ 1`. -/
def masterEnd (Ω : Module.End StateRing (boundaryModule P ι)) :
    Module.End StateRing (boundaryFunctionals n P.N ι ρ P.aPart deg StateRing) :=
  hbarPower 1 2 • laplacianEnd + residualEnd Ω

/-- Conjugation of this operator. -/
theorem residualEnd_masterEnd {S : Module.End StateRing (boundaryModule P ι)}
    (hS : ∀ F m, HasDegree m F.1 → HasDegree m (S F).1)
    (hT : ∀ F m, HasDegree m F.1 → HasDegree m (T F).1) (hST : T * S = 1)
    (Ω : Module.End StateRing (boundaryModule P ι)) {m : ℤ} (hm : HasDegree m F.1) :
    residualEnd T (masterEnd Ω (residualEnd S F)) = masterEnd (T * Ω * S) F := by
  have h := onBoundaryFields_coordinateLaplacian (residualEnd S F) hT
    (hasDegree_residualEnd F hS hm)
  have h' : residualEnd T (laplacianEnd (residualEnd S F)) = laplacianEnd F :=
    (Subtype.ext h : _ = laplacianEnd (residualEnd T (residualEnd S F))).trans (by
      rw [← residualEnd_mul, hST, residualEnd_one])
  rw [masterEnd, masterEnd, LinearMap.add_apply, LinearMap.add_apply, map_add, LinearMap.smul_apply,
    LinearMap.smul_apply, map_smul, h', residualEnd_mul, residualEnd_mul]

end Change

end Residual

/-- **The operator of the master equation.** -/
theorem masterOperator_eq_masterEnd [Fintype ι] (hn : n ≠ 0) (W : ResidualSpace P)
    {V : BFLikeTheory n P.M (1 : ι → ℤ)} {Ω : Module.End StateRing (boundaryModule P ι)}
    (hΩ : ∀ F ∈ boundaryModule P ι, onFunctions Ω F = W.boundaryOperator V F)
    (F : boundaryFunctionals n P.N ι W.Res P.aPart W.deg StateRing) :
    W.masterOperator V F.1 = (masterEnd Ω F).1 := by
  refine congrArg (_ + ·) (Eq.trans ?_ (onBoundaryFields_congr hΩ F.2).symm)
  rw [onBoundaryFields_eq (P := P) 0 0]
  refine (W.boundaryOperator_eq_of_mem V F.2.1 0 0).trans (funext fun l =>
    (boundaryOperator_eq_extend_eta (coordinateData P W.deg 0) P.isClopen_aPart V.toInteraction
      P.boundaryOrientation W.propagator hn F.2.1 l).trans ?_)
  exact congrArg (_ * ·) (congrFun (W.boundaryOperator_eq_of_mem V (ρ := Empty)
    (isSymmetricFunctional_comp_withResidualTail (G := coordinateData P W.deg 0)
      ⟨F.2.1, F.2.2⟩ l).1 _ _).symm _)

end Supplements.BVBFV
