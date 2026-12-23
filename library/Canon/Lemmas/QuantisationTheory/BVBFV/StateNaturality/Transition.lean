/-
The state in other bases of the residual fields.
-/
import Canon.FieldTheory.BVBFV.GaugeEquivalence
import Canon.Lemmas.QuantisationTheory.BVBFV.StateNaturality.Substitution

/-!
# Changing the bases of the residual fields

For dual bases of the residual fields of two gauge fixings with equal representatives and
propagators, in particular of one gauge fixing, the states correspond under the change of
coordinates, and their integrals converge together.

## Main results

* `QuantisationTheory.BVBFV.comap_transition_feynmanState`
* `QuantisationTheory.BVBFV.feynmanStateConverges_of_bases`

This file contains lemmas and auxiliary definitions only.
-/

open scoped Manifold ContDiff
open Module BVBFV FieldTheoryResults.BVBFV

set_option maxSynthPendingDepth 3

noncomputable section

namespace QuantisationTheory.BVBFV

variable {n : ℕ} {P : PolarisedManifold n} {gf gf' : GaugeFixing P} {ι : Type}

/-- Gauge data with the residual variables of two choices of bases. -/
def combinedData (c : ResidualBases gf) (c' : ResidualBases gf') : GaugeData n P.M P.N where
  incl := P.incl
  aPart := P.aPart
  Res := c.gaugeData.Res ⊕ c'.gaugeData.Res
  deg
    | Sum.inl r => c.gaugeData.deg r
    | Sum.inr r => c'.gaugeData.deg r
  chi
    | Sum.inl r => c.gaugeData.chi r
    | Sum.inr r => c'.gaugeData.chi r
  chiDual
    | Sum.inl r => c.gaugeData.chiDual r
    | Sum.inr r => c'.gaugeData.chiDual r
  eta := gf'.propagator

variable (c : ResidualBases gf) (c' : ResidualBases gf')

/-- The variables of the first bases among the combined ones. -/
def leftPoint : (c.gaugeData.variables ι).Point → ((combinedData c c').variables ι).Point
  | ⟨Sum.inl (b, i, r), v⟩ => ⟨Sum.inl (b, i, Sum.inl r), v⟩
  | ⟨Sum.inr a, α⟩ => ⟨Sum.inr a, α⟩

/-- The variables of the second bases among the combined ones. -/
def rightPoint : (c'.gaugeData.variables ι).Point → ((combinedData c c').variables ι).Point
  | ⟨Sum.inl (b, i, r), v⟩ => ⟨Sum.inl (b, i, Sum.inr r), v⟩
  | ⟨Sum.inr a, α⟩ => ⟨Sum.inr a, α⟩

/-- The first embedding keeps the forms, the propagators being equal. -/
theorem preservesForms_leftPoint (heta : gf'.propagator = gf.propagator) :
    PreservesForms (ι := ι) (leftPoint c c') where
  incl := rfl
  eta := heta
  block := fun ⟨i, _⟩ => by rcases i with ⟨_, _, _⟩ | _ <;> rfl
  degree := fun ⟨i, _⟩ => by rcases i with ⟨_, _, _⟩ | _ <;> rfl
  leaf := fun ⟨i, _⟩ b' i' => by
    rcases i with ⟨b, i, r⟩ | a
    · constructor <;> rintro ⟨r', h⟩ <;> cases h <;> exact ⟨_, rfl⟩
    · simp [leftPoint]
  residual := fun ⟨i, v⟩ x => by
    rcases i with ⟨_ | _, _, _⟩ | _ <;> rfl
  boundary := fun ⟨i, v⟩ y => by
    rcases i with ⟨_ | _, _, _⟩ | _ <;> rfl

/-- The second embedding keeps the forms. -/
theorem preservesForms_rightPoint : PreservesForms (ι := ι) (rightPoint c c') where
  incl := rfl
  eta := rfl
  block := fun ⟨i, _⟩ => by rcases i with ⟨_, _, _⟩ | _ <;> rfl
  degree := fun ⟨i, _⟩ => by rcases i with ⟨_, _, _⟩ | _ <;> rfl
  leaf := fun ⟨i, _⟩ b' i' => by
    rcases i with ⟨b, i, r⟩ | a
    · constructor <;> rintro ⟨r', h⟩ <;> cases h <;> exact ⟨_, rfl⟩
    · simp [rightPoint]
  residual := fun ⟨i, v⟩ x => by
    rcases i with ⟨_ | _, _, _⟩ | _ <;> rfl
  boundary := fun ⟨i, v⟩ y => by
    rcases i with ⟨_ | _, _, _⟩ | _ <;> rfl

/-- A variable of one basis and the images of its change of coordinates have forms adding up. -/
theorem transition_formSums (hA : gf'.repA = gf.repA) (hB : gf'.repB = gf.repB)
    (x : (c.gaugeData.variables ι).Point) :
    (∃ y, (c.transition ι c').apply x = [y] ∧ rightPoint c c' y = leftPoint c c' x) ∨
      CompositeIndex.block? x.1 = none ∧
        (∀ y ∈ (c.transition ι c').apply x, IsSameKind (rightPoint c c' y) (leftPoint c c' x)) ∧
        IsFormSum (leftPoint c c' x)
          fun j => rightPoint c c' (((c.transition ι c').apply x).get j) := by
  rcases x with ⟨⟨_ | _, i, ⟨p, j⟩⟩ | a, v⟩
  · refine Or.inr ⟨rfl, fun y hy => ?_, fun z => ?_⟩
    · obtain ⟨d, hd, rfl⟩ := List.mem_map.1 hy
      obtain ⟨j', rfl⟩ := (List.mem_ofFn' ..).1 hd
      refine ⟨rfl, rfl, rfl, fun b' i' => ?_⟩
      constructor <;> rintro ⟨r', h⟩ <;> cases h <;> exact ⟨_, rfl⟩
    · have hlen : ((c.transition ι c').apply ⟨Sum.inl (false, i, ⟨p, j⟩), v⟩).length =
          c'.rank p := by simp [GradedMap.apply, ResidualBases.transition]
      let F : Fin (c'.rank p) → EuclideanSpace ℝ (Fin (n + 1)) [⋀^Fin (n + 1 - p.1)]→L[ℝ] ℝ := fun k =>
        ((c'.basisB p).repr (c.basisB p j) k * (show ℝ from v)) •
          (show EuclideanSpace ℝ (Fin (n + 1)) [⋀^Fin (n + 1 - p.1)]→L[ℝ] ℝ from (gf'.repB _ (c'.basisB p k)).1.1 z)
      refine ⟨n + 1 - p.1, fun k => F (Fin.cast hlen k), congrArg (Sigma.mk (n + 1 - p.1)) ?_, fun k => ?_⟩
      · refine Eq.trans ?_ (Fintype.sum_equiv (finCongr hlen) _ _ fun _ => rfl).symm
        change (show ℝ from v) • (gf.repB _ (c.basisB p j)).1.1 z = _
        conv_lhs => rw [← (c'.basisB p).sum_repr (c.basisB p j), ← hB]
        simp only [F, map_sum, map_smul, Submodule.coe_sum, Submodule.coe_smul, Finset.sum_apply,
          Pi.smul_apply]
        exact Finset.smul_sum.trans (Finset.sum_congr rfl fun k _ =>
          (smul_smul ..).trans (congrArg (· • _) (mul_comm _ _)))
      · have hget : ((c.transition ι c').apply ⟨Sum.inl (false, i, ⟨p, j⟩), v⟩).get k =
            (⟨Sum.inl (false, i, ⟨p, Fin.cast hlen k⟩),
              ((c'.basisB p).repr (c.basisB p j) (Fin.cast hlen k) * (show ℝ from v) : ℝ)⟩ :
                (c'.gaugeData.variables ι).Point) := by
          exact (List.getElem_map _).trans (congrArg
            (fun d : Σ i', ℝ →ₗ[ℝ] (c'.gaugeData.variables ι).space i' => (⟨d.1, d.2 (show ℝ from v)⟩ : (c'.gaugeData.variables ι).Point)) (List.getElem_ofFn _))
        exact (congrArg (fun y => residualForm (G := combinedData c c') (l := [rightPoint c c' y])
          0 z) hget).trans rfl
  · refine Or.inr ⟨rfl, fun y hy => ?_, fun z => ?_⟩
    · obtain ⟨d, hd, rfl⟩ := List.mem_map.1 hy
      obtain ⟨j', rfl⟩ := (List.mem_ofFn' ..).1 hd
      refine ⟨rfl, rfl, rfl, fun b' i' => ?_⟩
      constructor <;> rintro ⟨r', h⟩ <;> cases h <;> exact ⟨_, rfl⟩
    · have hlen : ((c.transition ι c').apply ⟨Sum.inl (true, i, ⟨p, j⟩), v⟩).length =
          c'.rank p := by simp [GradedMap.apply, ResidualBases.transition]
      let F : Fin (c'.rank p) → EuclideanSpace ℝ (Fin (n + 1)) [⋀^Fin (p.1)]→L[ℝ] ℝ := fun k =>
        ((c'.basisA p).repr (c.basisA p j) k * (show ℝ from v)) •
          (show EuclideanSpace ℝ (Fin (n + 1)) [⋀^Fin (p.1)]→L[ℝ] ℝ from (gf'.repA _ (c'.basisA p k)).1.1 z)
      refine ⟨p.1, fun k => F (Fin.cast hlen k), congrArg (Sigma.mk (p.1)) ?_, fun k => ?_⟩
      · refine Eq.trans ?_ (Fintype.sum_equiv (finCongr hlen) _ _ fun _ => rfl).symm
        change (show ℝ from v) • (gf.repA _ (c.basisA p j)).1.1 z = _
        conv_lhs => rw [← (c'.basisA p).sum_repr (c.basisA p j), ← hA]
        simp only [F, map_sum, map_smul, Submodule.coe_sum, Submodule.coe_smul, Finset.sum_apply,
          Pi.smul_apply]
        exact Finset.smul_sum.trans (Finset.sum_congr rfl fun k _ =>
          (smul_smul ..).trans (congrArg (· • _) (mul_comm _ _)))
      · have hget : ((c.transition ι c').apply ⟨Sum.inl (true, i, ⟨p, j⟩), v⟩).get k =
            (⟨Sum.inl (true, i, ⟨p, Fin.cast hlen k⟩),
              ((c'.basisA p).repr (c.basisA p j) (Fin.cast hlen k) * (show ℝ from v) : ℝ)⟩ :
                (c'.gaugeData.variables ι).Point) := by
          exact (List.getElem_map _).trans (congrArg
            (fun d : Σ i', ℝ →ₗ[ℝ] (c'.gaugeData.variables ι).space i' => (⟨d.1, d.2 (show ℝ from v)⟩ : (c'.gaugeData.variables ι).Point)) (List.getElem_ofFn _))
        exact (congrArg (fun y => residualForm (G := combinedData c c') (l := [rightPoint c c' y])
          0 z) hget).trans rfl
  · exact Or.inl ⟨⟨Sum.inr a, v⟩, rfl, rfl⟩

variable {V : Interaction n P.M ι}

/-- **The state does not see the bases**: with equal representatives and propagators it
corresponds under the change of coordinates, if the integrals of the second converge. -/
theorem comap_transition_feynmanState (hA : gf'.repA = gf.repA) (hB : gf'.repB = gf.repB)
    (heta : gf'.propagator = gf.propagator)
    (hconv : FeynmanStateConverges V c'.gaugeData P.orientation P.boundaryOrientation) :
    comap (c.transition ι c')
        (feynmanState V c'.gaugeData P.orientation P.boundaryOrientation) =
      feynmanState V c.gaugeData P.orientation P.boundaryOrientation :=
  (comap_feynmanState_of_formSums (preservesForms_leftPoint c c' heta)
    (preservesForms_rightPoint c c') (c.transition ι c') (transition_formSums c c' hA hB) hconv).2

/-- Convergence does not see the bases. -/
theorem feynmanStateConverges_of_bases (hA : gf'.repA = gf.repA) (hB : gf'.repB = gf.repB)
    (heta : gf'.propagator = gf.propagator)
    (hconv : FeynmanStateConverges V c'.gaugeData P.orientation P.boundaryOrientation) :
    FeynmanStateConverges V c.gaugeData P.orientation P.boundaryOrientation :=
  (comap_feynmanState_of_formSums (preservesForms_leftPoint c c' heta)
    (preservesForms_rightPoint c c') (c.transition ι c') (transition_formSums c c' hA hB) hconv).1

end QuantisationTheory.BVBFV
