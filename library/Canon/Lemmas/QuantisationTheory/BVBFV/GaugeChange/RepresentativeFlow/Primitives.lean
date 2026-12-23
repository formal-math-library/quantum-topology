/-
Changes of representatives by primitives of both sides are exact.
-/
import Canon.Lemmas.QuantisationTheory.BVBFV.GaugeChange.RepresentativeFlow.Sides
import Canon.Lemmas.QuantisationTheory.BVBFV.Reduction.WickSeries
import Canon.Lemmas.QuantisationTheory.BVBFV.GaugeChange.SpaceDifference.ChangeDifferential

/-!
# A change of the representatives by primitives is exact

For primitives `a`, `b` of the two sides of a space of residual fields, the state of the forms
`χ + d a + a D`, the changed dual representatives and the propagator moved by `a × ψ` and by the
products of the new representatives with `b` differs from that of the space by a value of the
master operator with the derivation by the differential.  The representatives move first on one
side, then on the other, so on each leg the products are constant.

## Main results

* `QuantisationTheory.BVBFV.exists_primitive_firstSide`
* `QuantisationTheory.BVBFV.exists_primitive_secondSide`
* `QuantisationTheory.BVBFV.exists_primitive_changeForms`
-/

open Set
open scoped Manifold ContDiff
open Manifold Manifold.LocalCohomology FieldTheoryResults.BV

set_option maxSynthPendingDepth 3

noncomputable section

namespace QuantisationTheory.BVBFV

open _root_.BVBFV FieldTheoryResults.BVBFV

variable {n : ℕ} {P : PolarisedManifold n} (W : ResidualSpace P)
  (a : PrimitivesA W) (b : PrimitivesB W)

/-- The moved representatives carry the differential. -/
theorem extDeriv_chi_add_smul (s : ℝ) (r : W.Res) (x : P.M)
    (w : Fin (W.deg r + 1) → EuclideanSpace ℝ (Fin (n + 1))) :
    Manifold.extDeriv (𝓡∂ (n + 1)) (W.chi r + s • changeFormA a r).1 x w =
      ∑ q, W.differential r q *
        wedgeValue [⟨W.deg q, (W.chi q + s • changeFormA a q).1 x⟩] w := by
  have e : Manifold.extDeriv (𝓡∂ (n + 1)) (W.chi r + s • changeFormA a r).1 x w =
      Manifold.extDeriv (𝓡∂ (n + 1)) (W.chi r).1 x w +
        s * Manifold.extDeriv (𝓡∂ (n + 1)) (changeFormA a r).1 x w :=
    DFunLike.congr_fun ((((W.chi r).2.1.isSmoothFormOn univ).extDeriv_add
      (((changeFormA a r).2.1.isSmoothFormOn univ).smul s) (mem_univ x)).trans
      (congrArg (_ + ·) (congrFun (Manifold.extDeriv_smul s (changeFormA a r).1) x))) w
  rw [e, W.extDeriv_chi r x w, extDeriv_changeFormA a r x w, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun q _ => ?_
  refine Eq.trans ?_ (congrArg (_ * ·) ((wedgeValue_add (V := EuclideanSpace ℝ (Fin (n + 1)))
    [] [] (q := W.deg q)
    (show EuclideanSpace ℝ (Fin (n + 1)) [⋀^Fin (W.deg q)]→L[ℝ] ℝ from (W.chi q).1 x)
    (s • show EuclideanSpace ℝ (Fin (n + 1)) [⋀^Fin (W.deg q)]→L[ℝ] ℝ from
      (changeFormA a q).1 x) w).trans
      (congrArg (_ + ·) (wedgeValue_smul (V := EuclideanSpace ℝ (Fin (n + 1))) [] []
        (q := W.deg q) s
        (show EuclideanSpace ℝ (Fin (n + 1)) [⋀^Fin (W.deg q)]→L[ℝ] ℝ from
          (changeFormA a q).1 x) w)))).symm
  simp only [List.nil_append]
  ring

/-- The moved dual representatives carry the differential, if their changes do. -/
theorem extDeriv_chiDual_add_smul
    (hb : ∀ r x (w : Fin (n + 1 - W.deg r + 1) → EuclideanSpace ℝ (Fin (n + 1))),
      Manifold.extDeriv (𝓡∂ (n + 1)) (changeFormB b r).1 x w = ∑ q, dualSign W q *
        W.differential q r * wedgeValue [⟨n + 1 - W.deg q, (changeFormB b q).1 x⟩] w)
    (s : ℝ) (r : W.Res) (x : P.M)
    (w : Fin (n + 1 - W.deg r + 1) → EuclideanSpace ℝ (Fin (n + 1))) :
    Manifold.extDeriv (𝓡∂ (n + 1)) (W.chiDual r + s • changeFormB b r).1 x w =
      ∑ q, (-1) ^ (n + 1 + W.deg q) * W.differential q r *
        wedgeValue [⟨n + 1 - W.deg q, (W.chiDual q + s • changeFormB b q).1 x⟩] w := by
  have e : Manifold.extDeriv (𝓡∂ (n + 1)) (W.chiDual r + s • changeFormB b r).1 x w =
      Manifold.extDeriv (𝓡∂ (n + 1)) (W.chiDual r).1 x w +
        s * Manifold.extDeriv (𝓡∂ (n + 1)) (changeFormB b r).1 x w :=
    DFunLike.congr_fun ((((W.chiDual r).2.1.isSmoothFormOn univ).extDeriv_add
      (((changeFormB b r).2.1.isSmoothFormOn univ).smul s) (mem_univ x)).trans
      (congrArg (_ + ·) (congrFun (Manifold.extDeriv_smul s (changeFormB b r).1) x))) w
  rw [e, W.extDeriv_chiDual r x w, hb r x w, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun q _ => ?_
  refine Eq.trans ?_ (congrArg (_ * ·) ((wedgeValue_add (V := EuclideanSpace ℝ (Fin (n + 1)))
    [] [] (q := n + 1 - W.deg q)
    (show EuclideanSpace ℝ (Fin (n + 1)) [⋀^Fin (n + 1 - W.deg q)]→L[ℝ] ℝ from (W.chiDual q).1 x)
    (s • show EuclideanSpace ℝ (Fin (n + 1)) [⋀^Fin (n + 1 - W.deg q)]→L[ℝ] ℝ from
      (changeFormB b q).1 x) w).trans
      (congrArg (_ + ·) (wedgeValue_smul (V := EuclideanSpace ℝ (Fin (n + 1))) [] []
        (q := n + 1 - W.deg q) s
        (show EuclideanSpace ℝ (Fin (n + 1)) [⋀^Fin (n + 1 - W.deg q)]→L[ℝ] ℝ from
          (changeFormB b q).1 x) w)))).symm
  simp only [List.nil_append, dualSign]
  ring

/-- The derivative of a propagator moved by a smooth multiple. -/
theorem extDeriv_add_smul_eq {η μ : P.PairForm n} (hη : IsSmoothOnTwoPoints P η)
    (hμ : Manifold.IsSmoothForm ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) μ) (s : ℝ) {x : P.M × P.M}
    (hx : x.1 ≠ x.2)
    (w : Fin (n + 1) → EuclideanSpace ℝ (Fin (n + 1)) × EuclideanSpace ℝ (Fin (n + 1))) :
    Manifold.extDeriv ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) (η + s • μ) x w =
      Manifold.extDeriv ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) η x w +
        s * Manifold.extDeriv ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) μ x w := by
  rw [Manifold.extDeriv_add_apply
    ((hη.contDiffWithinAt x hx).differentiableWithinAt (by simp))
    (((isSmoothOnTwoPoints_of_isSmoothForm (hμ.const_smul s)).contDiffWithinAt x
      hx).differentiableWithinAt (by simp))]
  exact congrArg (_ + ·) (DFunLike.congr_fun (congrFun (Manifold.extDeriv_smul s μ) x) w)

/-- The propagators moved by products differ from the first by smooth forms with the conditions. -/
theorem isRegular_add_sub {μ : P.PairForm n} (hμ : μ ∈ pairForms P n) (s : ℝ) :
    IsRegular P univ (W.propagator + s • μ - W.propagator) := by
  rw [add_sub_cancel_left]
  exact isRegular_of_mem_pairForms (Submodule.smul_mem _ s hμ)

/-- **The forms of the first leg.** -/
theorem isComplexForms_firstSide (s : ℝ) :
    IsComplexForms W (W.propagator + s • firstSum W a W.chiDual)
      (fun r => (W.chi r + s • changeFormA a r).1) (fun r => (W.chiDual r).1) where
  isRegular_sub := isRegular_add_sub W (productSum_mem _ _ _ _) s
  chi_mem r := (W.chi r + s • changeFormA a r).2
  chiDual_mem r := (W.chiDual r).2
  extDeriv_chi := extDeriv_chi_add_smul W a s
  extDeriv_chiDual := W.extDeriv_chiDual
  extDeriv_eta x hx w := by
    rw [extDeriv_add_smul_eq W.smooth_propagator (isSmoothForm_productSum _ _ _ _) s hx w,
      W.extDeriv_propagator x hx w, extDeriv_firstSum W a W.chiDual W.extDeriv_chiDual x w,
      Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun r _ => ?_
    refine Eq.trans ?_ (congrArg (_ * ·) ((crossValue_add_left (W.chi r).1
      (s • (changeFormA a r).1) _ x.1 w).trans (congrArg (_ + ·)
        (crossValue_smul_left s (changeFormA a r).1 _ x.1 w)))).symm
    show _ = (-1 : ℝ) ^ (n + (n + 1) * W.deg r) * (_ + s * _)
    rw [kernelSign]
    ring

/-- **The forms of the second leg.** -/
theorem isComplexForms_secondSide
    (hb : ∀ r x (w : Fin (n + 1 - W.deg r + 1) → EuclideanSpace ℝ (Fin (n + 1))),
      Manifold.extDeriv (𝓡∂ (n + 1)) (changeFormB b r).1 x w = ∑ q, dualSign W q *
        W.differential q r * wedgeValue [⟨n + 1 - W.deg q, (changeFormB b q).1 x⟩] w)
    (s : ℝ) :
    IsComplexForms W (W.propagator + firstSum W a W.chiDual +
        s • secondSum W (fun r => W.chi r + changeFormA a r) b)
      (fun r => (W.chi r + changeFormA a r).1)
      (fun r => (W.chiDual r + s • changeFormB b r).1) where
  isRegular_sub := by
    rw [add_assoc, add_sub_cancel_left]
    exact isRegular_of_mem_pairForms (Submodule.add_mem _ (productSum_mem _ _ _ _)
      (Submodule.smul_mem _ s (productSum_mem _ _ _ _)))
  chi_mem r := (W.chi r + changeFormA a r).2
  chiDual_mem r := (W.chiDual r + s • changeFormB b r).2
  extDeriv_chi := by simpa using extDeriv_chi_add_smul W a 1
  extDeriv_chiDual := extDeriv_chiDual_add_smul W b hb s
  extDeriv_eta x hx w := by
    have hA := (isComplexForms_firstSide W a 1)
    simp only [one_smul] at hA
    rw [extDeriv_add_smul_eq hA.smooth_eta (isSmoothForm_productSum _ _ _ _) s hx w,
      hA.extDeriv_eta x hx w,
      extDeriv_secondSum W _ (by simpa using extDeriv_chi_add_smul W a 1) b x w,
      Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun r _ => ?_
    refine Eq.trans ?_ (congrArg (_ * ·) ((crossValue_add_right _ (W.chiDual r).1
      (s • (changeFormB b r).1) x.2 w).trans (congrArg (_ + ·)
        (crossValue_smul_right s _ (changeFormB b r).1 x.2 w)))).symm
    show _ = (-1 : ℝ) ^ (n + (n + 1) * W.deg r) * (_ + s * _)
    rw [kernelSign]
    ring

variable {ι : Type} [Fintype ι] [DecidableEq ι] (hn : n ≠ 0) {V : Interaction n P.M ι}
  (hcme : V.SatisfiesCME) (hV : V.IsUnimodular)

include hn hcme hV

open Classical in
/-- **The first leg is exact.** -/
theorem exists_primitive_firstSide
    (hhidden : ∀ s : ℝ, HiddenFacesVanish V (W.gaugeData.withForms
      (W.propagator + s • firstSum W a W.chiDual) (fun r => (W.chi r + s • changeFormA a r).1)
      (fun r => (W.chiDual r).1))) :
    ∃ ζ : List (W.gaugeData.variables ι).Point → StateRing,
      ζ ∈ formalFunctionals (W.gaugeData.variables ι) StateRing ∧
        IsWordSymmetric W.gaugeData ζ ∧ HasDegree (-1) ζ ∧
        HasWindow (flowWindow W (inA := fun _ => false) (hp := firstTests_le W)
          (β := fun t => (a t.1).1) Subtype.val (firstTests_target W) V) ζ ∧
        ∀ l, masterOperator V W.gaugeData P.boundaryOrientation ζ l +
            constantCoefficient ((-1) ^ (n + 1) * Complex.I) 1 *
              derivation (residualDifferential W ι) ζ l =
          feynmanState V (W.gaugeData.withForms (W.propagator + firstSum W a W.chiDual)
              (fun r => (W.chi r + changeFormA a r).1) (fun r => (W.chiDual r).1))
              P.orientation P.boundaryOrientation l -
            feynmanState V W.gaugeData P.orientation P.boundaryOrientation l := by
  have he : ∀ s : ℝ, W.propagator + -s • -firstSum W a W.chiDual =
      W.propagator + s • firstSum W a W.chiDual := fun s => by rw [neg_smul_neg]
  obtain ⟨ζ, h₁, h₂, h₃, h₄, h₅⟩ := exists_primitive_flow W
    (T := firstTests W) (inA := fun _ => false) (hp := firstTests_le W)
    (β := fun t => (a t.1).1) Subtype.val (firstTests_target W) (η₀ := W.propagator)
    (μ := -firstSum W a W.chiDual) (χS := fun s r => (W.chi r + s • changeFormA a r).1)
    (χdS := fun _ r => (W.chiDual r).1) hn hcme hV
    (fun s => by rw [he]; exact isComplexForms_firstSide W a s)
    (fun s => by rw [he]; exact hhidden s) (fun t => (a t.1).2.1)
    (fun t y hy => (a t.1).2.2 y (by simpa [PolarisedManifold.bPart] using hy))
    (isSmoothForm_productSum _ _ _ _).neg
    (fun s q u => pairs_firstTests W a W.chiDual q u)
    (fun s r x w => by
      rw [flowFormA_firstTests]
      show (W.chi r).1 x w + s * (changeFormA a r).1 x w =
        ((W.chi r).1 x w + 0 * (changeFormA a r).1 x w) + s * (changeFormA a r).1 x w
      ring)
    (fun s r x w => by simp [flowFormB])
  refine ⟨ζ, h₁, h₂, h₃, h₄, fun l => (h₅ l).trans (congrArg₂ (· - ·) ?_ ?_)⟩
  · exact feynmanState_withForms_congr (G := W.gaugeData) V
      ((he 1).trans (by rw [one_smul])) (funext fun r => by rw [one_smul]) rfl l
  · exact feynmanState_withForms_congr (G := W.gaugeData) V rfl
      (funext fun r => by rw [zero_smul, add_zero]) rfl l

open Classical in
/-- **The second leg is exact.** -/
theorem exists_primitive_secondSide
    (hb : ∀ r x (w : Fin (n + 1 - W.deg r + 1) → EuclideanSpace ℝ (Fin (n + 1))),
      Manifold.extDeriv (𝓡∂ (n + 1)) (changeFormB b r).1 x w = ∑ q, dualSign W q *
        W.differential q r * wedgeValue [⟨n + 1 - W.deg q, (changeFormB b q).1 x⟩] w)
    (hhidden : ∀ s : ℝ, HiddenFacesVanish V (W.gaugeData.withForms
      (W.propagator + firstSum W a W.chiDual +
        s • secondSum W (fun r => W.chi r + changeFormA a r) b)
      (fun r => (W.chi r + changeFormA a r).1)
      (fun r => (W.chiDual r + s • changeFormB b r).1))) :
    ∃ ζ : List (W.gaugeData.variables ι).Point → StateRing,
      ζ ∈ formalFunctionals (W.gaugeData.variables ι) StateRing ∧
        IsWordSymmetric W.gaugeData ζ ∧ HasDegree (-1) ζ ∧
        HasWindow (flowWindow W (inA := fun _ => true) (hp := secondTests_le W)
          (β := fun t => (b t.1).1) Subtype.val (secondTests_target W) V) ζ ∧
        ∀ l, masterOperator V W.gaugeData P.boundaryOrientation ζ l +
            constantCoefficient ((-1) ^ (n + 1) * Complex.I) 1 *
              derivation (residualDifferential W ι) ζ l =
          feynmanState V (W.gaugeData.withForms (W.propagator + firstSum W a W.chiDual +
                secondSum W (fun r => W.chi r + changeFormA a r) b)
              (fun r => (W.chi r + changeFormA a r).1)
              (fun r => (W.chiDual r + changeFormB b r).1)) P.orientation P.boundaryOrientation l -
            feynmanState V (W.gaugeData.withForms (W.propagator + firstSum W a W.chiDual)
              (fun r => (W.chi r + changeFormA a r).1) (fun r => (W.chiDual r).1))
              P.orientation P.boundaryOrientation l := by
  set A : ∀ r, relativeForms (𝓡∂ (n + 1)) P.M (𝓡 n) P.incl P.aPart (W.deg r) :=
    fun r => W.chi r + changeFormA a r
  have he : ∀ s : ℝ, W.propagator + firstSum W a W.chiDual + -s • -secondSum W A b =
      W.propagator + firstSum W a W.chiDual + s • secondSum W A b := fun s => by rw [neg_smul_neg]
  obtain ⟨ζ, h₁, h₂, h₃, h₄, h₅⟩ := exists_primitive_flow W
    (T := secondTests W) (inA := fun _ => true) (hp := secondTests_le W)
    (β := fun t => (b t.1).1) Subtype.val (secondTests_target W)
    (η₀ := W.propagator + firstSum W a W.chiDual) (μ := -secondSum W A b)
    (χS := fun _ r => (A r).1) (χdS := fun s r => (W.chiDual r + s • changeFormB b r).1)
    hn hcme hV (fun s => by rw [he]; exact isComplexForms_secondSide W a b hb s)
    (fun s => by rw [he]; exact hhidden s) (fun t => (b t.1).2.1)
    (fun t y hy => (b t.1).2.2 y (by simpa [PolarisedManifold.bPart] using hy))
    (isSmoothForm_productSum _ _ _ _).neg
    (fun s q u => pairs_secondTests W b A q u)
    (fun s r x w => by simp [flowFormA])
    (fun s r x w => by
      rw [flowFormB_secondTests]
      show (W.chiDual r).1 x w + s * (changeFormB b r).1 x w =
        ((W.chiDual r).1 x w + 0 * (changeFormB b r).1 x w) + s * (changeFormB b r).1 x w
      ring)
  refine ⟨ζ, h₁, h₂, h₃, h₄, fun l => (h₅ l).trans (congrArg₂ (· - ·) ?_ ?_)⟩
  · exact feynmanState_withForms_congr (G := W.gaugeData) V
      ((he 1).trans (by rw [one_smul])) rfl (funext fun r => by rw [one_smul]) l
  · exact feynmanState_withForms_congr (G := W.gaugeData) V rfl rfl
      (funext fun r => by rw [zero_smul, add_zero]) l

omit hcme hV [DecidableEq ι] in
/-- The operator of the exact parts is additive. -/
theorem masterOperator_residualDifferential_add
    (X Y : List (W.gaugeData.variables ι).Point → StateRing) (c : StateRing)
    (l : List (W.gaugeData.variables ι).Point) :
    masterOperator V W.gaugeData P.boundaryOrientation (X + Y) l +
        c * derivation (residualDifferential W ι) (X + Y) l =
      (masterOperator V W.gaugeData P.boundaryOrientation X l +
          c * derivation (residualDifferential W ι) X l) +
        (masterOperator V W.gaugeData P.boundaryOrientation Y l +
          c * derivation (residualDifferential W ι) Y l) := by
  simp only [masterOperator, Pi.add_apply, residualLaplacian_add, boundaryOperator_add V hn,
    derivation_add, mul_add]
  ring

open Classical in
/-- **A change of representatives by primitives is exact.** -/
theorem exists_primitive_changeForms
    (hb : ∀ r x (w : Fin (n + 1 - W.deg r + 1) → EuclideanSpace ℝ (Fin (n + 1))),
      Manifold.extDeriv (𝓡∂ (n + 1)) (changeFormB b r).1 x w = ∑ q, dualSign W q *
        W.differential q r * wedgeValue [⟨n + 1 - W.deg q, (changeFormB b q).1 x⟩] w)
    (hhiddenA : ∀ s : ℝ, HiddenFacesVanish V (W.gaugeData.withForms
      (W.propagator + s • firstSum W a W.chiDual) (fun r => (W.chi r + s • changeFormA a r).1)
      (fun r => (W.chiDual r).1)))
    (hhiddenB : ∀ s : ℝ, HiddenFacesVanish V (W.gaugeData.withForms
      (W.propagator + firstSum W a W.chiDual +
        s • secondSum W (fun r => W.chi r + changeFormA a r) b)
      (fun r => (W.chi r + changeFormA a r).1)
      (fun r => (W.chiDual r + s • changeFormB b r).1))) :
    ∃ (ζ : List (W.gaugeData.variables ι).Point → StateRing)
      (w : List (W.gaugeData.variables ι).Point → ℕ → Finset ℤ),
      ζ ∈ formalFunctionals (W.gaugeData.variables ι) StateRing ∧
        IsWordSymmetric W.gaugeData ζ ∧ HasDegree (-1) ζ ∧ HasWindow w ζ ∧
        ∀ l, masterOperator V W.gaugeData P.boundaryOrientation ζ l +
            constantCoefficient ((-1) ^ (n + 1) * Complex.I) 1 *
              derivation (residualDifferential W ι) ζ l =
          feynmanState V (W.gaugeData.withForms (W.propagator + firstSum W a W.chiDual +
                secondSum W (fun r => W.chi r + changeFormA a r) b)
              (fun r => (W.chi r + changeFormA a r).1)
              (fun r => (W.chiDual r + changeFormB b r).1)) P.orientation P.boundaryOrientation l -
            feynmanState V W.gaugeData P.orientation P.boundaryOrientation l := by
  obtain ⟨ζ₁, a₁, a₂, a₃, a₄, a₅⟩ := exists_primitive_firstSide W a hn hcme hV hhiddenA
  obtain ⟨ζ₂, b₁, b₂, b₃, b₄, b₅⟩ := exists_primitive_secondSide W a b hn hcme hV hb hhiddenB
  refine ⟨ζ₁ + ζ₂, fun l K => flowWindow W (inA := fun _ => false) (hp := firstTests_le W)
        (β := fun t => (a t.1).1) Subtype.val (firstTests_target W) V l K ∪
      flowWindow W (inA := fun _ => true) (hp := secondTests_le W) (β := fun t => (b t.1).1)
        Subtype.val (secondTests_target W) V l K, Submodule.add_mem _ a₁ b₁,
    fun pre post inA u v x y q α => ?_, fun l hl => ?_, fun l K e he => ?_, fun l => ?_⟩
  · rw [Pi.add_apply, Pi.add_apply, a₂ pre post inA u v x y q α, b₂ pre post inA u v x y q α,
      mul_add]
  · rw [Pi.add_apply, a₃ l hl, b₃ l hl, add_zero]
  · rw [Finset.mem_union, not_or] at he
    rw [Pi.add_apply, (isLinearMap_seriesCoefficient K e).map_add, a₄ l K e he.1, b₄ l K e he.2,
      add_zero]
  · rw [masterOperator_residualDifferential_add W hn, a₅ l, b₅ l]
    abel

end QuantisationTheory.BVBFV

end
