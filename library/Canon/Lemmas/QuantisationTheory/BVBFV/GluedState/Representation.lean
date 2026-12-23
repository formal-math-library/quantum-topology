/-
A reduced space with cohomological coordinates comes from a gauge fixing and the same bases.
-/
import Canon.Lemmas.QuantisationTheory.BVBFV.CohomologicalFields
import Canon.Lemmas.QuantisationTheory.BVBFV.GluedState.CancelledBounds
import Canon.Lemmas.QuantisationTheory.BVBFV.MasterEquationFree
import Canon.Lemmas.QuantisationTheory.BVBFV.Reduction.Reduced.Space

/-!
# The gauge fixing of a reduced space

A reduction of a space of residual fields to the coordinates of dual bases of the two cohomologies,
with a kernel, gives a space without differential whose classes are these bases.  Its cycles give
representatives and its propagator completes them to a gauge fixing, in which the same bases are
dual.  The Feynman series of these data is the state of the reduced space, so they represent the
space if that state is a fibre integral along the reduction.

## Main definitions

* `QuantisationTheory.BVBFV.GluedState.reducedFixing`: the gauge fixing.
* `QuantisationTheory.BVBFV.GluedState.reducedBases`: the bases in it.

## Main results

* `QuantisationTheory.BVBFV.GluedState.reducedBases_gaugeData`: the forms are those of the space.
* `QuantisationTheory.BVBFV.GluedState.isRepresentedBy_reducedBases`: the representation.

This file contains lemmas and auxiliary definitions only.
-/

open scoped Manifold ContDiff Classical
open Module BVBFV FieldTheoryResults.BVBFV

set_option maxSynthPendingDepth 3

noncomputable section

namespace QuantisationTheory.BVBFV.GluedState

variable {n : ℕ} {P : PolarisedManifold n} {W : ResidualSpace P} {gf : GaugeFixing P}
  {c : ResidualBases gf} {M : Bool → c.gaugeData.Res → W.Res → ℝ} {K : W.Res → W.Res → ℝ}
  (hM : IsResidualReduction W (ResidualSpace.ofBases c) M)
  (hK : IsReducedKernel W (ResidualSpace.ofBases c) M K)

/-- The differential of the reduced space vanishes. -/
theorem differential_reducedSpace (r s : (reducedSpace hM hK).Res) :
    (reducedSpace hM hK).differential r s = 0 :=
  rfl

/-- The classes of the forms of the reduced space are the elements of the bases. -/
theorem classA_cycleForm_single (p : Fin (n + 2)) (j : Fin (c.rank p)) :
    P.classA (p : ℕ) (cycleForm (reducedSpace hM hK) (p : ℕ)
      (coordinateCycle (W := reducedSpace hM hK) (differential_reducedSpace hM hK) (p : ℕ)
        ⟨(⟨p, j⟩ : c.gaugeData.Res), rfl⟩)) = c.basisA p j := by
  rw [← gf.classA_repA (p : ℕ) (c.basisA p j)]
  set t : c.gaugeData.Res := ⟨p, j⟩
  refine hM.2.2.2.2.1 (p : ℕ) (Pi.single t 1) (gf.repA _ (c.basisA p j)) _
    (fun u hu => Pi.single_eq_of_ne (fun e : u = t => hu (e ▸ rfl)) _) fun x w => ⟨?_, ?_⟩
  · refine Eq.trans ?_ (Finset.sum_eq_single t
      (fun u _ hu => mul_eq_zero_of_left (Pi.single_eq_of_ne hu _) _)
      fun h => absurd (Finset.mem_univ t) h).symm
    have hsingle : ∀ η : EuclideanSpace ℝ (Fin (n + 1)) [⋀^Fin (p : ℕ)]→L[ℝ] ℝ,
        η w = (Pi.single t (1 : ℝ) : c.gaugeData.Res → ℝ) t * wedgeValue [⟨_, η⟩] w :=
      fun η => by
      rw [wedgeValue_singleton_apply, Pi.single_eq_same, one_mul]
    exact hsingle _
  · exact (formA_apply (reducedSpace hM hK) _ _ x w).trans (sum_wedgeValue_formA hM _ x w)

/-- The classes of the dual forms of the reduced space are the elements of the dual bases. -/
theorem classB_coordinateCocycle_single (p : Fin (n + 2)) (j : Fin (c.rank p)) :
    P.classB (n + 1 - (p : ℕ)) (coordinateCocycle (W := reducedSpace hM hK)
      (differential_reducedSpace hM hK) _
      ⟨(⟨p, j⟩ : c.gaugeData.Res), rfl⟩) = c.basisB p j := by
  rw [← gf.classB_repB (n + 1 - (p : ℕ)) (c.basisB p j)]
  set t : c.gaugeData.Res := ⟨p, j⟩
  refine hM.2.2.2.2.2 (n + 1 - (p : ℕ)) (Pi.single t 1) (gf.repB _ (c.basisB p j)) _
    (fun u hu => Pi.single_eq_of_ne (fun e : u = t => hu (e ▸ rfl)) _) fun x w => ⟨?_, ?_⟩
  · refine Eq.trans ?_ (Finset.sum_eq_single t
      (fun u _ hu => mul_eq_zero_of_left (Pi.single_eq_of_ne hu _) _)
      fun h => absurd (Finset.mem_univ t) h).symm
    have hsingle : ∀ η : EuclideanSpace ℝ (Fin (n + 1)) [⋀^Fin (n + 1 - (p : ℕ))]→L[ℝ] ℝ,
        η w = (Pi.single t (1 : ℝ) : c.gaugeData.Res → ℝ) t * wedgeValue [⟨_, η⟩] w :=
      fun η => by
      rw [wedgeValue_singleton_apply, Pi.single_eq_same, one_mul]
    exact hsingle _
  · exact (formB_apply (reducedSpace hM hK) _ _ x w).trans (sum_wedgeValue_formB hM _ x w)

/-- The representatives among the `A`-forms: the cycles of the reduced space. -/
def reducedRepA (q : ℕ) : P.cohomologyA q →ₗ[ℝ] P.closedA q :=
  cycleForm (reducedSpace hM hK) q ∘ₗ (LinearEquiv.ofBijective
    (P.classA q ∘ₗ cycleForm (reducedSpace hM hK) q)
    ⟨injective_classA_cycleForm (differential_reducedSpace hM hK) q,
      surjective_classA_cycleForm (reducedSpace hM hK) q⟩).symm.toLinearMap

/-- The representatives among the `B`-forms: combinations of the closed dual forms. -/
def reducedRepB (q : ℕ) : P.cohomologyB q →ₗ[ℝ] P.closedB q :=
  (exists_classBasisB (W := reducedSpace hM hK)
      (differential_reducedSpace hM hK) q).choose.constr ℝ
    (coordinateCocycle (W := reducedSpace hM hK) (differential_reducedSpace hM hK) q)

/-- The representative of a basis element is the form of the space. -/
theorem reducedRepA_basisA (p : Fin (n + 2)) (j : Fin (c.rank p)) :
    (reducedRepA hM hK (p : ℕ) (c.basisA p j)).1 =
      (reducedSpace hM hK).chi ⟨p, j⟩ := by
  rw [← classA_cycleForm_single hM hK p j, reducedRepA]
  refine (congrArg (fun a => (cycleForm (reducedSpace hM hK) (p : ℕ) a).1)
    (LinearEquiv.symm_apply_apply _ (coordinateCycle (W := reducedSpace hM hK)
      (differential_reducedSpace hM hK) (p : ℕ)
      ⟨(⟨p, j⟩ : c.gaugeData.Res), rfl⟩))).trans ?_
  exact (formA_single _ _).trans (dif_pos rfl)

/-- The representative of a dual basis element is the dual form of the space. -/
theorem reducedRepB_basisB (p : Fin (n + 2)) (j : Fin (c.rank p)) :
    (reducedRepB hM hK (n + 1 - (p : ℕ)) (c.basisB p j)).1 =
      (reducedSpace hM hK).chiDual ⟨p, j⟩ := by
  rw [← classB_coordinateCocycle_single hM hK p j, reducedRepB,
    ← (exists_classBasisB (W := reducedSpace hM hK) (differential_reducedSpace hM hK)
      _).choose_spec, Basis.constr_basis]
  exact (formB_single _ _).trans (dif_pos rfl)

/-- The bases are dual for the representatives. -/
theorem duality_reducedRep (p : Fin (n + 2)) (i j : Fin (c.rank p)) :
    P.wedgeIntegral (reducedRepB hM hK _ (c.basisB p i)).1.1
      (reducedRepA hM hK _ (c.basisA p j)).1.1 = if i = j then 1 else 0 := by
  rw [reducedRepB_basisB, reducedRepA_basisA]
  obtain ⟨h₁, h₂⟩ := (reducedSpace hM hK).duality ⟨p, i⟩ ⟨p, j⟩ rfl
  by_cases h : i = j
  · exact (h₁ (by rw [h])).trans (if_pos h).symm
  · exact (h₂ fun e => h (eq_of_heq (Sigma.mk.inj e).2)).trans (if_neg h).symm

/-- **The gauge fixing of a reduced space.** -/
def reducedFixing : GaugeFixing P where
  repA := reducedRepA hM hK
  classA_repA q x :=
    (LinearEquiv.ofBijective (P.classA q ∘ₗ cycleForm (reducedSpace hM hK) q)
      ⟨injective_classA_cycleForm (differential_reducedSpace hM hK) q,
        surjective_classA_cycleForm (reducedSpace hM hK) q⟩).apply_symm_apply x
  repB := reducedRepB hM hK
  classB_repB q :=
    LinearMap.congr_fun (Basis.ext (f₁ := P.classB q ∘ₗ reducedRepB hM hK q) (f₂ := LinearMap.id)
      (exists_classBasisB (W := reducedSpace hM hK)
        (differential_reducedSpace hM hK) q).choose fun r => by
        rw [LinearMap.comp_apply, reducedRepB, Basis.constr_basis]
        exact ((exists_classBasisB (W := reducedSpace hM hK)
          (differential_reducedSpace hM hK) q).choose_spec r).symm)
  propagator := (reducedSpace hM hK).propagator
  isPropagator := ⟨(reducedSpace hM hK).smooth_propagator, (reducedSpace hM hK).propagator_aPart,
    (reducedSpace hM hK).propagator_bPart,
    ⟨c.rank, c.basisA, c.basisB, duality_reducedRep hM hK, fun x hx w => by
      rw [(reducedSpace hM hK).extDeriv_propagator x hx w]
      simp only [Finset.mul_sum]
      rw [← Fintype.sum_sigma']
      refine Finset.sum_congr rfl fun t _ => ?_
      rw [reducedRepA_basisA, reducedRepB_basisB]
      rfl⟩,
    (reducedSpace hM hK).propagator_sphere⟩

/-- The same bases in the gauge fixing of the reduced space. -/
def reducedBases : ResidualBases (reducedFixing hM hK) where
  rank := c.rank
  basisA := c.basisA
  basisB := c.basisB
  duality := duality_reducedRep hM hK

/-- **The forms of these bases are those of the reduced space.** -/
theorem reducedBases_gaugeData :
    (reducedBases hM hK).gaugeData = (reducedSpace hM hK).gaugeData := by
  unfold ResidualBases.gaugeData ResidualSpace.gaugeData
  congr 1
  · exact (funext fun r : c.gaugeData.Res =>
      congrArg Subtype.val (reducedRepA_basisA hM hK r.1 r.2))
  · exact (funext fun r : c.gaugeData.Res =>
      congrArg Subtype.val (reducedRepB_basisB hM hK r.1 r.2))

/-- The reduction goes to the cohomological fields of these bases. -/
theorem isResidualReduction_reducedBases :
    IsResidualReduction W (ResidualSpace.ofBases (reducedBases hM hK)) M := by
  obtain ⟨h₁, h₂, h₃, h₄, h₅, h₆⟩ := isResidualReduction_reducedSpace hM hK
  refine ⟨h₁, h₂, h₃, h₄, fun q a β' β ha hval => h₅ q a β' β ha fun x w =>
      ⟨(hval x w).1.trans (Finset.sum_congr rfl fun t _ => ?_), (hval x w).2⟩,
    fun q a β' β ha hval => h₆ q a β' β ha fun x w =>
      ⟨(hval x w).1.trans (Finset.sum_congr rfl fun t _ => ?_), (hval x w).2⟩⟩
  · exact congrArg
      (fun η : (Manifold.relativeForms (𝓡∂ (n + 1)) P.M (𝓡 n) P.incl P.aPart (t.1 : ℕ)) =>
      a t * wedgeValue [⟨(t.1 : ℕ), η.1 x⟩] w) (reducedRepA_basisA hM hK t.1 t.2)
  · exact congrArg
      (fun η : (Manifold.relativeForms (𝓡∂ (n + 1)) P.M (𝓡 n) P.incl P.bPart
          (n + 1 - (t.1 : ℕ))) =>
        a t * wedgeValue [⟨n + 1 - (t.1 : ℕ), η.1 x⟩] w) (reducedRepB_basisB hM hK t.1 t.2)

variable {ι : Type} [Fintype ι] [DecidableEq ι]

omit [Fintype ι] [DecidableEq ι] in
/-- Equal forms give equal Feynman series. -/
theorem feynmanState_congr (V : Interaction n P.M ι) {G G' : GaugeData n P.M P.N} (h : G = G') :
    HEq (feynmanState V G P.orientation P.boundaryOrientation)
      (feynmanState V G' P.orientation P.boundaryOrientation) := by
  subst h
  rfl

/-- **The Feynman series in these bases is the state of the reduced space.** -/
theorem feynmanState_reducedBases (V : Interaction n P.M ι) :
    feynmanState V (reducedBases hM hK).gaugeData P.orientation P.boundaryOrientation =
      (reducedSpace hM hK).state V :=
  Eq.trans (b := feynmanState V (reducedSpace hM hK).gaugeData P.orientation P.boundaryOrientation)
    (eq_of_heq (feynmanState_congr V (reducedBases_gaugeData hM hK)))
    (MasterEquationFree.state_eq_feynmanState V (reducedSpace hM hK)
      (differential_reducedSpace hM hK)).symm

/-- **The bases represent the space** if the state of the reduced space is a fibre integral along
the reduction. -/
theorem isRepresentedBy_reducedBases (V : Interaction n P.M ι) {ε : LaurentSeries ℂ}
    (h : ∃ L, IsFibreIntegral n P.aPart W.deg c.gaugeData.deg (componentMatrix ι M) L (W.state V)
      ((reducedSpace hM hK).state V) ε) :
    IsRepresentedBy V W (reducedBases hM hK) :=
  ⟨M, ε, isResidualReduction_reducedBases hM hK, feynmanState_reducedBases hM hK V ▸ h⟩

end QuantisationTheory.BVBFV.GluedState

end
