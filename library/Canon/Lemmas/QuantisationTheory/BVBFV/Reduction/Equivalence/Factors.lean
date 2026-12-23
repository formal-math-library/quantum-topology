/-
The operator of the master equation on the factors of states.
-/
import Canon.Lemmas.QuantisationTheory.BVBFV.Reduction.Equivalence.Complex
import Canon.Lemmas.QuantisationTheory.BVBFV.Reduction.Equivalence.Koszul
import Canon.Lemmas.QuantisationTheory.BVBFV.Reduction.Equivalence.WickTransform

/-!
# The operator of the master equation on the factors of states

Past the exponential of the residual action `ħ² Δ + t Ω` acts on functionals with boundedly many
residual fields.  The exponential of a homotopy contraction carries this operator to that of the
image of a smaller space, and for the latter the restriction to the smaller space is an isomorphism
on cohomology.

## Main results

* `QuantisationTheory.BVBFV.wickTransform_twistedOperator`: the exponential of a contraction.
* `QuantisationTheory.BVBFV.comap_twistedOperator`: the restriction.
* `QuantisationTheory.BVBFV.exists_comap_componentMatrix_eq`,
  `QuantisationTheory.BVBFV.exists_twistedOperator_eq`: the restriction on cohomology.
-/

open scoped Manifold ContDiff Classical Matrix
open BVBFV FieldTheoryResults.BVBFV

set_option maxSynthPendingDepth 3

noncomputable section

namespace QuantisationTheory.BVBFV

variable {n : ℕ} {P : PolarisedManifold n} {ι : Type} [Fintype ι]
  {V : BFLikeTheory n P.M (1 : ι → ℤ)} {W W' : ResidualSpace P} {M : Bool → W'.Res → W.Res → ℝ}
  {c : Matrix (Bool × ι × W.Res) (Bool × ι × W.Res) ℝ} {t : StateRing}
  {X : List (W.gaugeData.variables ι).Point → StateRing}

/-- The operator on factors, for the boundary operator of the same space. -/
theorem twistedOperator_self :
    twistedOperator V W t c X = twistedLaplacian W c X +
      t • BVBFV.boundaryOperator V.toInteraction W.gaugeData P.boundaryOrientation X :=
  rfl

/-- The operator on factors is additive. -/
theorem twistedOperator_add (hn : n ≠ 0) (X Y : List (W.gaugeData.variables ι).Point → StateRing) :
    twistedOperator V W t c (X + Y) = twistedOperator V W t c X + twistedOperator V W t c Y := by
  rw [twistedOperator_self, twistedOperator_self, twistedOperator_self,
    StatementNotions.BVBFV.boundaryOperator_add hn P.isClopen_aPart, twistedLaplacian,
    twistedLaplacian, twistedLaplacian, secondOrder_add, derivation_add]
  simp only [smul_add]
  abel

/-! ### The exponential of a contraction -/

/-- The exponential of a contraction vanishes at zero. -/
theorem wickTransform_zero : wickTransform c 0 = 0 := by
  have h := wickTransform_smul (c := c) 0 (zero_mem (boundedFunctionals W ι)).2
  rwa [zero_smul, zero_smul] at h

/-- The exponential of a contraction is injective. -/
theorem eq_of_wickTransform_eq
    (hc : ∀ y z, coordinateDegree W.deg y + coordinateDegree W.deg z ≠ 0 → c y z = 0)
    (hX : X ∈ boundedFunctionals W ι) {Y : List (W.gaugeData.variables ι).Point → StateRing}
    (hY : Y ∈ boundedFunctionals W ι) (h : wickTransform c X = wickTransform c Y) : X = Y := by
  rw [← wickTransform_neg_wickTransform hc hX, h, wickTransform_neg_wickTransform hc hY]

/-- The exponential of a contraction is surjective, also in each degree. -/
theorem exists_wickTransform_eq
    (hc : ∀ y z, coordinateDegree W.deg y + coordinateDegree W.deg z ≠ 0 → c y z = 0)
    (hX : X ∈ boundedFunctionals W ι) :
    ∃ Z ∈ boundedFunctionals W ι, wickTransform c Z = X ∧ ∀ d, HasDegree d X → HasDegree d Z := by
  have h : ∀ y z, coordinateDegree W.deg y + coordinateDegree W.deg z ≠ 0 → (-c) y z = 0 :=
    fun y z hyz => by rw [Matrix.neg_apply, hc y z hyz, neg_zero]
  refine ⟨wickTransform (-c) X, wickTransform_mem_boundedFunctionals hX, ?_, fun d hd =>
    hasDegree_wickTransform h hX hd⟩
  simpa only [neg_neg] using wickTransform_neg_wickTransform h hX

/-- **The exponential of a homotopy contraction** carries the operator to that of the image. -/
theorem wickTransform_twistedOperator [DecidableEq ι] (hn : n ≠ 0)
    (hV : V.toInteraction.IsUnimodular) (hhidden : HiddenFacesVanish V.toInteraction W.gaugeData)
    (hM : IsResidualReduction W W' M) (hc : IsHomotopyTensor W W' M c)
    (hX : X ∈ boundedFunctionals W ι) :
    wickTransform c (twistedOperator V W t (pairingMatrix n W.deg) X) =
      twistedOperator V W t (imageTensor W W' ι M) (wickTransform c X) := by
  have h₁ := twistedLaplacian_mem_boundedFunctionals hX (pairingMatrix n W.deg)
  have h₂ : BVBFV.boundaryOperator V.toInteraction W.gaugeData P.boundaryOrientation X ∈
      boundedFunctionals W ι :=
    boundaryOperator_mem_boundedFunctionals (W' := W) hn V.satisfiesCME_toInteraction hV hhidden hX
  rw [twistedOperator_self, twistedOperator_self,
    wickTransform_add h₁.2 (Submodule.smul_mem _ t h₂).2, wickTransform_smul t h₂.2,
    wickTransform_twistedLaplacian hn hM hc hX, wickTransform_boundaryOperator hn hc.homogeneous hX]

/-! ### The restriction to a smaller space -/

/-- The restriction to the smaller space carries the operator of the image to that of the smaller
space. -/
theorem comap_twistedOperator (hn : n ≠ 0) (hM : IsResidualReduction W W' M)
    (hX : X ∈ boundedFunctionals W ι) :
    comap (substitutionMap (componentMatrix ι M)) (twistedOperator V W t (imageTensor W W' ι M) X) =
      twistedOperator V W t (pairingMatrix n W'.deg)
        (comap (substitutionMap (componentMatrix ι M)) X) := by
  rw [twistedOperator, comap_add, comap_smul, comap_componentMatrix_twistedLaplacian hM hX.1.1,
    ← boundaryOperator_comap _ _ _ hn]
  rfl

variable {Y : List (W'.gaugeData.variables ι).Point → StateRing}

/-- The pullback along the projection carries the operator of the smaller space to that of the
image. -/
theorem comap_projectionMatrix_twistedOperator (hn : n ≠ 0) (hM : IsResidualReduction W W' M)
    (hc : IsHomotopyTensor W W' M c) (hY : Y ∈ boundedFunctionals W' ι) :
    comap (substitutionMap (projectionMatrix W W' ι M))
        (twistedOperator V W t (pairingMatrix n W'.deg) Y) =
      twistedOperator V W t (imageTensor W W' ι M)
        (comap (substitutionMap (projectionMatrix W W' ι M)) Y) := by
  have h := boundaryOperator_comap (projectionMatrix W W' ι M) V.toInteraction
    P.boundaryOrientation hn W.propagator Y
  rw [twistedOperator, twistedOperator, comap_add, comap_smul, h,
    comap_projectionMatrix_twistedLaplacian hM hc hY.1.1]

/-- **Closed functionals of the smaller space are restrictions of closed ones.** -/
theorem exists_comap_componentMatrix_eq (hn : n ≠ 0) (hM : IsResidualReduction W W' M)
    (hc : IsHomotopyTensor W W' M c) (hY : Y ∈ boundedFunctionals W' ι)
    (hY₀ : twistedOperator V W t (pairingMatrix n W'.deg) Y = 0) {d : ℤ} (hd : HasDegree d Y) :
    ∃ X ∈ boundedFunctionals W ι, comap (substitutionMap (componentMatrix ι M)) X = Y ∧
      twistedOperator V W t (imageTensor W W' ι M) X = 0 ∧ HasDegree d X := by
  refine ⟨_, comap_mem_boundedFunctionals hY _, comap_componentMatrix_projectionMatrix hM hY.1.1,
    ?_, hasDegree_comap _ hd⟩
  rw [← comap_projectionMatrix_twistedOperator hn hM hc hY, hY₀]
  simpa only [zero_smul] using comap_smul (substitutionMap (projectionMatrix W W' ι M)) 0
    (0 : List (W'.gaugeData.variables ι).Point → StateRing)

/-- **A closed functional is exact if its restriction is.** -/
theorem exists_twistedOperator_eq [DecidableEq ι] (hn : n ≠ 0) (hV : V.toInteraction.IsUnimodular)
    (hhidden : HiddenFacesVanish V.toInteraction W.gaugeData) (hM : IsResidualReduction W W' M)
    (hc : IsHomotopyTensor W W' M c) (hX : X ∈ boundedFunctionals W ι)
    (hX₀ : twistedOperator V W t (imageTensor W W' ι M) X = 0) (hY : Y ∈ boundedFunctionals W' ι)
    (h : comap (substitutionMap (componentMatrix ι M)) X =
      twistedOperator V W t (pairingMatrix n W'.deg) Y) {d : ℤ} (hd : HasDegree (d + 1) X)
    (hd' : HasDegree d Y) :
    ∃ Z ∈ boundedFunctionals W ι, twistedOperator V W t (imageTensor W W' ι M) Z = X ∧
      HasDegree d Z := by
  have hΩ : BVBFV.boundaryOperator V.toInteraction W.gaugeData P.boundaryOrientation X ∈
      boundedFunctionals W ι :=
    boundaryOperator_mem_boundedFunctionals (W' := W) hn V.satisfiesCME_toInteraction hV hhidden hX
  have hK := master_koszulHomotopy hn V.toInteraction hM hc hX.1.1 hΩ.1.1 t
  refine ⟨comap (substitutionMap (projectionMatrix W W' ι M)) Y + koszulHomotopy W' M c X,
    add_mem (comap_mem_boundedFunctionals hY _) (koszulHomotopy_mem_boundedFunctionals hM hX), ?_,
    (hasDegree_comap _ hd').add (by simpa using hasDegree_koszulHomotopy hd)⟩
  have hK₀ : koszulHomotopy W' M c (0 : List (W.gaugeData.variables ι).Point → StateRing) = 0 := by
    simpa only [zero_smul] using koszulHomotopy_smul (W' := W') (M := M) (c := c) 0
      (0 : List (W.gaugeData.variables ι).Point → StateRing)
  rw [← twistedOperator_self, ← twistedOperator_self, hX₀, hK₀, add_zero, h,
    comap_projectionMatrix_twistedOperator hn hM hc hY] at hK
  rw [twistedOperator_add hn, hK]
  abel

end QuantisationTheory.BVBFV

end
