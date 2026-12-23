/-
Mirrored coordinates on the residual fields of a closed manifold of dimension three.
-/
import Canon.FieldTheory.BVBFV.FeynmanData
import Canon.Lemmas.FieldTheory.BVBFV.Propagator.CrossPeriods
import Canon.Lemmas.FieldTheory.BVBFV.Propagator.Representatives
import Canon.Lemmas.QuantisationTheory.BVBFV.SymmetricRepresentatives

/-!
# Mirrored coordinates on a manifold without boundary

Without boundary the two relative cohomologies are one.  On such a manifold of dimension three
take the same representatives for both, and in degrees two and three the bases dual to those in
degrees one and zero.  Then every basis element of degree `p` is the dual element of one of degree
`3 - p`, and a propagator for these representatives may be taken symmetric up to smooth forms.

## Main results

* `QuantisationTheory.BVBFV.TwoVertexThree.exists_mirroredGauge`: **the gauge fixing and
  coordinates.**

This file contains lemmas and auxiliary definitions only.
-/

open Set Filter Module
open scoped Manifold ContDiff Topology
open Manifold Manifold.LocalCohomology

set_option maxSynthPendingDepth 3

noncomputable section

namespace QuantisationTheory.BVBFV.TwoVertexThree

open _root_.BVBFV

variable {P : PolarisedManifold 2} [IsEmpty P.N]

/-- Without boundary the conditions on any two parts are the same. -/
def switch (s t : TopologicalSpace.Opens P.N) (q : ℕ) :
    LinearMap.ker (relativeExtDerivLinear (𝓡∂ (2 + 1)) P.M (𝓡 2) P.incl s q) →ₗ[ℝ]
      LinearMap.ker (relativeExtDerivLinear (𝓡∂ (2 + 1)) P.M (𝓡 2) P.incl t q) where
  toFun α :=
    ⟨⟨α.1.1, α.1.2.1, fun y => isEmptyElim y⟩, LinearMap.mem_ker.2 (LinearMap.mem_ker.1 α.2)⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- The cohomologies relative to two parts are then one. -/
def switchClass (s t : TopologicalSpace.Opens P.N) (q : ℕ) :
    P.dirichletCohomology s q →ₗ[ℝ]
      P.dirichletCohomology t q :=
  Submodule.mapQ _ _ (switch s t q) fun α hα => by
    show α.1.1 ∈ relativeExactForms (𝓡∂ (2 + 1)) P.M (𝓡 2) P.incl t q
    rcases q with _ | q
    · exact hα
    · obtain ⟨ζ, hζ⟩ := hα
      exact ⟨⟨ζ.1, ζ.2.1, fun y => isEmptyElim y⟩, hζ⟩

/-- It takes classes to classes. -/
theorem switchClass_relativeClass (s t : TopologicalSpace.Opens P.N) (q : ℕ)
    (α : LinearMap.ker (relativeExtDerivLinear (𝓡∂ (2 + 1)) P.M (𝓡 2) P.incl s q)) :
    switchClass s t q (P.dirichletClass s q α) =
      P.dirichletClass t q (switch s t q α) :=
  rfl

/-- Switching back gives back the class. -/
theorem switchClass_switchClass (s t : TopologicalSpace.Opens P.N) (q : ℕ)
    (x : P.dirichletCohomology s q) :
    switchClass t s q (switchClass s t q x) = x := by
  obtain ⟨α, rfl⟩ := Submodule.mkQ_surjective _ x
  rfl

/-- The identification as an equivalence. -/
def switchEquiv (s t : TopologicalSpace.Opens P.N) (q : ℕ) :
    P.dirichletCohomology s q ≃ₗ[ℝ]
      P.dirichletCohomology t q :=
  LinearEquiv.ofLinearMap (switchClass s t q) (switchClass t s q)
    (LinearMap.ext (switchClass_switchClass t s q)) (LinearMap.ext (switchClass_switchClass s t q))

omit [IsEmpty P.N] in
/-- In dimension three complementary forms commute under the integral. -/
theorem wedgeIntegral_comm {p q : ℕ} (hpq : p + q = 3)
    (η : (x : P.M) → TangentSpace (𝓡∂ (2 + 1)) x [⋀^Fin p]→L[ℝ] ℝ)
    (ζ : (x : P.M) → TangentSpace (𝓡∂ (2 + 1)) x [⋀^Fin q]→L[ℝ] ℝ) :
    P.wedgeIntegral η ζ = P.wedgeIntegral ζ η := by
  have heven : Even (p * q) := by
    rw [Nat.even_mul, Nat.even_iff, Nat.even_iff]
    omega
  rw [PolarisedManifold.wedgeIntegral, wedgeForms_comm η ζ, heven.neg_one_pow, one_smul,
    integral_castForm]
  rfl

/-- The degree of the mirror among two. -/
def mirrorIndex : Fin (2 + 2) → Fin 2 :=
  ![0, 1, 1, 0]

set_option maxHeartbeats 400000 in
-- the degrees of the mirrored bases are compared by unfolding
/-- **Mirrored gauge fixing and coordinates.** -/
theorem exists_mirroredGauge (P : PolarisedManifold 2) [IsEmpty P.N] :
    ∃ (gf : GaugeFixing P) (c : ResidualBases gf) (mirror : c.gaugeData.Res → c.gaugeData.Res),
      IsSymmetricUpToSmooth gf.propagator ∧ (∀ r, mirror (mirror r) = r) ∧
        ∀ r, c.gaugeData.deg (mirror r) + c.gaugeData.deg r = 3 ∧
          (⟨_, c.gaugeData.chi (mirror r)⟩ :
              Σ q : ℕ, (x : P.M) → TangentSpace (𝓡∂ (2 + 1)) x [⋀^Fin q]→L[ℝ] ℝ) =
            ⟨_, c.gaugeData.chiDual r⟩ := by
  choose repA hA hA0 using fun p => PolarisedManifold.exists_representatives P P.isClopen_aPart p
  let sA : TopologicalSpace.Opens P.N := ⟨P.aPart, P.isClopen_aPart.isOpen⟩
  let sB : TopologicalSpace.Opens P.N := ⟨P.bPart, P.isClopen_aPart.compl.isOpen⟩
  let φ : ∀ q, P.cohomologyA q ≃ₗ[ℝ] P.cohomologyB q := fun q => switchEquiv sA sB q
  let repB : ∀ q, P.cohomologyB q →ₗ[ℝ] P.closedB q := fun q =>
    switch sA sB q ∘ₗ repA q ∘ₗ (φ q).symm.toLinearMap
  have hB : ∀ q x, P.classB q (repB q x) = x := fun q x => by
    show P.classB q (switch sA sB q (repA q ((φ q).symm x))) = x
    rw [← switchClass_relativeClass]
    show (φ q) (P.classA q (repA q ((φ q).symm x))) = x
    rw [hA, LinearEquiv.apply_symm_apply]
  obtain ⟨η, hη, hsym⟩ := FieldTheoryResults.BVBFV.exists_isPropagator_isSymmetricUpToSmooth P hA hB
    (fun p x z hz => by obtain ⟨y, -, rfl⟩ := hz; exact isEmptyElim y)
    (fun p x z hz => by obtain ⟨y, -, rfl⟩ := hz; exact isEmptyElim y)
  let gf : GaugeFixing P := ⟨repA, hA, repB, hB, η, hη⟩
  obtain ⟨r, eA, eB, hdual⟩ := P.exists_dualBases hA hB
  let s : Fin 2 → ℕ := ![r 0, r 1]
  let bA : ∀ p : Fin (2 + 2), Basis (Fin (s (mirrorIndex p))) ℝ (P.cohomologyA p) := fun p =>
    match p with
    | 0 => eA 0
    | 1 => eA 1
    | 2 => (eB 1).map (φ 2).symm
    | 3 => (eB 0).map (φ 3).symm
  let bB : ∀ p : Fin (2 + 2), Basis (Fin (s (mirrorIndex p))) ℝ (P.cohomologyB (2 + 1 - p)) :=
    fun p => match p with
    | 0 => eB 0
    | 1 => eB 1
    | 2 => (eA 1).map (φ 1)
    | 3 => (eA 0).map (φ 0)
  have htwo : ∀ i j : Fin (r 1),
      P.wedgeIntegral (repA 1 ((φ 1).symm ((eA 1).map (φ 1) i))).1.1
        (repA 2 ((eB 1).map (φ 2).symm j)).1.1 = if i = j then 1 else 0 := fun i j => by
    rw [Basis.map_apply, Basis.map_apply, LinearEquiv.symm_apply_apply, wedgeIntegral_comm rfl]
    exact (hdual 1 j i).trans (if_congr eq_comm rfl rfl)
  have hthree : ∀ i j : Fin (r 0),
      P.wedgeIntegral (repA 0 ((φ 0).symm ((eA 0).map (φ 0) i))).1.1
        (repA 3 ((eB 0).map (φ 3).symm j)).1.1 = if i = j then 1 else 0 := fun i j => by
    rw [Basis.map_apply, Basis.map_apply, LinearEquiv.symm_apply_apply, wedgeIntegral_comm rfl]
    exact (hdual 0 j i).trans (if_congr eq_comm rfl rfl)
  have hdual' : ∀ p i j, P.wedgeIntegral (repB _ (bB p i)).1.1 (repA _ (bA p j)).1.1 =
      if i = j then 1 else 0 := by
    intro p
    fin_cases p
    · exact hdual 0
    · exact hdual 1
    · exact htwo
    · exact hthree
  let c : ResidualBases gf := ⟨fun p => s (mirrorIndex p), bA, bB, hdual'⟩
  have hrev : ∀ p : Fin (2 + 2), mirrorIndex p.rev = mirrorIndex p := by decide
  let mirror : c.gaugeData.Res → c.gaugeData.Res := fun x =>
    ⟨x.1.rev, Fin.cast (congrArg s (hrev x.1).symm) x.2⟩
  refine ⟨gf, c, mirror, hsym, fun x => Sigma.ext (Fin.rev_rev x.1) ?_, ?_⟩
  · obtain ⟨p, i⟩ := x
    fin_cases p <;> rfl
  rintro ⟨p, i⟩
  fin_cases p
  · exact ⟨rfl, congrArg (fun x => (⟨3, x⟩ :
      Σ q : ℕ, (x : P.M) → TangentSpace (𝓡∂ (2 + 1)) x [⋀^Fin q]→L[ℝ] ℝ))
        (congrArg (fun x => (repA 3 x).1.1) ((eB 0).map_apply (φ 3).symm i))⟩
  · exact ⟨rfl, congrArg (fun x => (⟨2, x⟩ :
      Σ q : ℕ, (x : P.M) → TangentSpace (𝓡∂ (2 + 1)) x [⋀^Fin q]→L[ℝ] ℝ))
        (congrArg (fun x => (repA 2 x).1.1) ((eB 1).map_apply (φ 2).symm i))⟩
  · exact ⟨rfl, congrArg (fun x => (⟨1, x⟩ :
      Σ q : ℕ, (x : P.M) → TangentSpace (𝓡∂ (2 + 1)) x [⋀^Fin q]→L[ℝ] ℝ))
        (congrArg (fun x => (repA 1 x).1.1)
          (((φ 1).symm_apply_apply _).symm.trans
            (congrArg (φ 1).symm ((eA 1).map_apply (φ 1) i).symm)))⟩
  · exact ⟨rfl, congrArg (fun x => (⟨0, x⟩ :
      Σ q : ℕ, (x : P.M) → TangentSpace (𝓡∂ (2 + 1)) x [⋀^Fin q]→L[ℝ] ℝ))
        (congrArg (fun x => (repA 0 x).1.1)
          (((φ 0).symm_apply_apply _).symm.trans
            (congrArg (φ 0).symm ((eA 0).map_apply (φ 0) i).symm)))⟩

end QuantisationTheory.BVBFV.TwoVertexThree

end
