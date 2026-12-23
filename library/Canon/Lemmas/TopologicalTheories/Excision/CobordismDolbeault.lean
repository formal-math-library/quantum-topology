/-
The complex linear part of the linearised operator of a cobordism.
-/
import Canon.Lemmas.TopologicalTheories.Excision.DolbeaultPart
import Canon.Lemmas.TopologicalTheories.Excision.StandardHomotopy
import Canon.Lemmas.GaugeAnalysis.ComplexFramingSign.Cobordism

/-!
# The complex linear operator of a cobordism

The homotopy that orients the linearised operator `D_c` of a cobordism ends at the complex linear
part of `D_c`, with its self-dual summand doubled.  On smooth 1-forms this operator is
`∂̄_c + ∂̄_c*`, up to a complex linear term of order zero and the complex linear part of the
derivative of the perturbation.

## Main definitions and results

* `FarTopology.Excision.CobordismData.perturbDeriv`: the derivative of the perturbation.
* `FarTopology.Excision.CobordismData.deformed_one_eq_dolbeault`: the end of the homotopy.
* `FarTopology.Excision.CobordismData.dolbeault_eq_complexPart_add`: the operator `∂̄_c + ∂̄_c*` as
  an expression in the linearised operator without perturbation.
* `FarTopology.Excision.CobordismData.dolbeault_spec`: it is complex linear on the Sobolev spaces.
-/

open InstantonWeb
open scoped ContDiff Manifold

noncomputable section

namespace FarTopology.Excision.CobordismData

open GaugeAnalysis.ComplexField

variable {L L' : TwistedLink} {φ : AddSubgroup (signClasses L.Y)}
  {φ' : AddSubgroup (signClasses L'.Y)} {W : Type} [TopologicalSpace W]
  [ChartedSpace (EuclideanSpace ℝ (Fin 4)) W] [T2Space W] [IsManifold (𝓡 4) ∞ W]
  {a : TwistedFloerData L φ} {b : TwistedFloerData L' φ'} {left : ℝ × L.Y → W}
  {right : ℝ × L'.Y → W} {S₄ w₄ : Set W} {φ₄ : AddSubgroup (signClasses W)}
  (X : CobordismData a b left right S₄ w₄ φ₄)
  (α : MarkedConnection a.atlas Set.univ L.curve) (β : MarkedConnection b.atlas Set.univ L'.curve)
  (c : MarkedConnection X.atlas Set.univ w₄)

/-- The derivative of the perturbation at a connection, doubled. -/
def perturbDeriv (u : FrameOneForm X.atlas) : FrameZeroForm X.atlas × FrameTwoForm X.atlas :=
  (0, fun i z μ ν => (2 : ℝ) •
    deriv (fun s : ℝ => X.perturb α β c (c.form + s • u) i z μ ν) 0)

/-- On smooth 1-forms the linearised operator with its self-dual summand doubled is
`-d_B* + 2 d_B⁺` and the derivative of the perturbation. -/
theorem doubled_linearised {u : FrameOneForm X.atlas} (hu : c.bundle.IsOneForm u)
    {i : X.atlas.Index} {z : Coord 4} (hz : z ∈ X.atlas.domain i) :
    (deformed.doubled (X.linearised α β c u)).1 i z =
        (ComplexField.deformation X.metric c.form u + X.perturbDeriv α β c u).1 i z ∧
      (deformed.doubled (X.linearised α β c u)).2 i z =
        (ComplexField.deformation X.metric c.form u + X.perturbDeriv α β c u).2 i z := by
  classical
  simp only [linearised, extendForms, if_pos hu]
  constructor
  · simp only [deformed.doubled, linearised.operator, if_pos hz]
    exact (add_zero _).symm
  · funext μ ν
    have h : (linearised.operator X.metric c.form (X.perturb α β c) u).2 i z μ ν =
        selfDual X.metric (covCurl c.form u) i z μ ν +
          deriv (fun s : ℝ => X.perturb α β c (c.form + s • u) i z μ ν) 0 :=
      if_pos hz
    exact (congrArg ((2 : ℝ) • ·) h).trans (smul_add (2 : ℝ)
      (selfDual X.metric (covCurl c.form u) i z μ ν) _)

/-- **The complex linear operator of a cobordism.**  On smooth 1-forms the end of the homotopy is
`∂̄_c + ∂̄_c*` with two terms added: one of order zero, which is complex linear and depends on the
metric and the almost complex structure only, and the complex linear part of the derivative of the
perturbation. -/
theorem deformed_one_eq_dolbeault {u : FrameOneForm X.atlas} (hu : c.bundle.IsOneForm u)
    {i : X.atlas.Index} {z : Coord 4} (hz : z ∈ X.atlas.domain i) :
    (X.deformed α β c (fun _ => 1) u).1 i z = (X.dolbeault c u -
        X.complexField.complexPart X.complexField.orderZero u +
          X.complexField.complexPart (X.perturbDeriv α β c) u).1 i z ∧
      (X.deformed α β c (fun _ => 1) u).2 i z = (X.dolbeault c u -
        X.complexField.complexPart X.complexField.orderZero u +
          X.complexField.complexPart (X.perturbDeriv α β c) u).2 i z := by
  have hI : c.bundle.IsOneForm (X.complexField.oneFormI u) := isOneForm_oneFormI _ hu
  have h1 := X.complexField.complexPart_congr
    (D := fun u => deformed.doubled (X.linearised α β c u))
    (D' := fun u => ComplexField.deformation X.metric c.form u + X.perturbDeriv α β c u)
    (u := u) (i := i) (z := z)
    (by
      rintro v (rfl | rfl)
      · exact X.doubled_linearised α β c hu hz
      · exact X.doubled_linearised α β c hI hz)
  have h2 := X.complexField.complexPart_deformation c.form u hz fun μ =>
    ((hu.1 i μ).contDiffAt ((X.atlas.isOpen_domain i).mem_nhds hz)).differentiableAt (by simp)
  rw [ComplexField.complexPart_add] at h1
  have h3 : (X.dolbeault c u).1 i z = (X.complexField.dolbeault c.form u).1 i z := if_pos hz
  have h4 : (X.dolbeault c u).2 i z = (X.complexField.dolbeault c.form u).2 i z := if_pos hz
  rw [(GaugeAnalysis.ComplexCobordism.deformed_one X α β c u).trans (smul_sub (2 : ℝ)⁻¹
    (deformed.doubled (X.linearised α β c u)) _).symm]
  refine ⟨h1.1.trans ?_, h1.2.trans ?_⟩
  · exact congrArg (· + _) (h2.1.trans (congrArg (· - _) h3.symm))
  · exact congrArg (· + _) (h2.2.trans (congrArg (· - _) h4.symm))

variable {α β}

/-- The linearised operator without perturbation is `-d_c* + 2 d_c⁺` on the charts. -/
theorem doubled_operator_of_mem (u : FrameOneForm X.atlas) {i : X.atlas.Index} {z : Coord 4}
    (hz : z ∈ X.atlas.domain i) :
    let v := deformed.doubled (linearised.operator X.metric c.form (fun _ => 0) u)
    v.1 i z = (ComplexField.deformation X.metric c.form u).1 i z ∧
      v.2 i z = (ComplexField.deformation X.metric c.form u).2 i z := by
  refine ⟨if_pos hz, ?_⟩
  have h : ∀ μ ν, (linearised.operator X.metric c.form (fun _ => 0) u).2 i z μ ν =
      selfDual X.metric (covCurl c.form u) i z μ ν := fun μ ν => (if_pos hz).trans (by simp)
  exact congrArg ((2 : ℝ) • ·) (funext fun μ => funext fun ν => h μ ν)

/-- The linearised operator without perturbation is zero off the charts. -/
theorem doubled_operator_of_notMem (u : FrameOneForm X.atlas) {i : X.atlas.Index} {z : Coord 4}
    (hz : z ∉ X.atlas.domain i) :
    let v := deformed.doubled (linearised.operator X.metric c.form (fun _ => 0) u)
    v.1 i z = 0 ∧ v.2 i z = 0 := by
  refine ⟨if_neg hz, ?_⟩
  have h : (linearised.operator X.metric c.form (fun _ => 0) u).2 i z = 0 :=
    funext fun μ => funext fun ν => if_neg hz
  change (2 : ℝ) • (linearised.operator X.metric c.form (fun _ => 0) u).2 i z = 0
  rw [h]
  module

/-- On 1-forms of class `C¹` the operator `∂̄_c + ∂̄_c*` is `-d_c* + 2 d_c⁺` and a term of order
zero. -/
theorem dolbeault_eq_add {u : FrameOneForm X.atlas}
    (hu : ∀ i, ∀ z ∈ X.atlas.domain i, DifferentiableAt ℝ (u i) z)
    (h0 : ∀ i, ∀ z ∉ X.atlas.domain i, u i z = 0) :
    X.dolbeault c u = deformed.doubled (linearised.operator X.metric c.form (fun _ => 0) u) +
      X.complexField.orderZero u := by
  refine ext_valueAt fun i z => ?_
  by_cases hz : z ∈ X.atlas.domain i
  · have h := X.complexField.dolbeault_eq c.form u hz fun μ => differentiableAt_pi.1 (hu i z hz) μ
    have h1 := X.doubled_operator_of_mem c u hz
    exact Prod.ext ((if_pos hz).trans (h.1.trans (congrArg (· + _) h1.1.symm)))
      ((if_pos hz).trans (h.2.trans (congrArg (· + _) h1.2.symm)))
  · have h1 := X.doubled_operator_of_notMem c u hz
    have h2 : (X.complexField.orderZero u).2 i z = 0 := funext fun μ => funext fun ν => by
      simp only [ComplexField.orderZero, h0 i z hz]
      exact end3_ext fun k => by simp
    exact Prod.ext ((if_neg hz).trans ((add_zero _).symm.trans (congrArg (· + 0) h1.1.symm)))
      ((if_neg hz).trans ((add_zero _).symm.trans (congrArg₂ (· + ·) h1.2.symm h2.symm)))

/-- **The operator `∂̄_c + ∂̄_c*` as an expression in `D = -d_c* + 2 d_c⁺`**, the linearised
operator without perturbation.  It is the complex linear part of `D` and the part along functions
and the Kähler form of the rest of `D`. -/
theorem dolbeault_eq_complexPart_add (u : FrameOneForm X.atlas) :
    let D (u : FrameOneForm X.atlas) :=
      deformed.doubled (linearised.operator X.metric c.form (fun _ => 0) u)
    X.dolbeault c u = X.complexField.complexPart D u +
      X.complexField.kaehlerPart (D u - X.complexField.complexPart D u) := by
  intro D
  refine ext_valueAt fun i z => ?_
  by_cases hz : z ∈ X.atlas.domain i
  · have h := X.complexField.dolbeault_eq_complexPart_add c.form u hz
    have hD := fun v => X.doubled_operator_of_mem c v hz
    have hC := X.complexField.complexPart_congr (D := D)
      (D' := ComplexField.deformation X.metric c.form) (u := u) (i := i) (z := z) fun v _ => hD v
    have hK := X.complexField.kaehlerPart_congr (v := D u - X.complexField.complexPart D u)
      (v' := ComplexField.deformation X.metric c.form u -
        X.complexField.complexPart (ComplexField.deformation X.metric c.form) u) (i := i) (z := z)
      (congrArg₂ (· - ·) (hD u).1 hC.1) (congrArg₂ (· - ·) (hD u).2 hC.2)
    exact Prod.ext ((if_pos hz).trans (h.1.trans (congrArg₂ (· + ·) hC.1.symm hK.1.symm)))
      ((if_pos hz).trans (h.2.trans (congrArg₂ (· + ·) hC.2.symm hK.2.symm)))
  · have hC := X.complexField.complexPart_congr (D := D) (D' := fun _ => 0) (u := u) (i := i)
      (z := z) fun v _ => X.doubled_operator_of_notMem c v hz
    have hD := X.doubled_operator_of_notMem c u hz
    have h0 : X.complexField.complexPart (fun _ => 0) u = 0 := by
      rw [ComplexField.complexPart, ComplexField.valueI_zero]
      module
    rw [h0] at hC
    have hK := X.complexField.kaehlerPart_congr (v := D u - X.complexField.complexPart D u)
      (v' := 0) (i := i) (z := z) ((congrArg₂ (· - ·) hD.1 hC.1).trans (sub_zero _))
      ((congrArg₂ (· - ·) hD.2 hC.2).trans (sub_zero _))
    have h1 : X.complexField.kaehlerPart 0 = 0 := by
      have h2 : X.complexField.valueI ((X.complexField.valueI 0).1, 0) = 0 := by
        rw [ComplexField.valueI_zero]
        exact ComplexField.valueI_zero _
      exact (congrArg ((0, 0) + ·) h2).trans (add_zero _)
    rw [h1] at hK
    exact Prod.ext ((if_neg hz).trans ((add_zero _).symm.trans
      (congrArg₂ (· + ·) hC.1.symm hK.1.symm))) ((if_neg hz).trans ((add_zero _).symm.trans
        (congrArg₂ (· + ·) hC.2.symm hK.2.symm)))

/-- **The operator `∂̄_c + ∂̄_c*` is complex linear** on the weighted Sobolev spaces. -/
theorem dolbeault_spec (ε : ℝ) : ∃ E : Submodule ℝ (FrameOneForm X.atlas),
    (E : Set (FrameOneForm X.atlas)) = X.variations c ε ∧
      (IsLinearMap ℝ fun u : E => X.dolbeault c u) ∧
        ∀ u ∈ E, X.dolbeault c (X.complexField.oneFormI u) =
          X.complexField.valueI (X.dolbeault c u) := by
  obtain ⟨E, hE⟩ := exists_submodule_weightedForms X.leftEnd X.rightEnd ε c.bundle
  have hd : ∀ u ∈ E, ∀ i, ∀ z ∈ X.atlas.domain i, DifferentiableAt ℝ (u i) z := fun u hu =>
    (isC1_of_mem_weightedForms (hE.le hu)).differentiableAt
  have h0 : ∀ u ∈ E, ∀ i, ∀ z ∉ X.atlas.domain i, u i z = 0 := fun u hu i z hz => by
    obtain ⟨φ, hφ, h, -⟩ := hE.le hu
    exact tendsto_nhds_unique (h i z) (by simp only [(hφ _).1.2.1 i z hz, tendsto_const_nhds])
  have key : ∀ u ∈ E, ∀ v ∈ E, ∀ r : ℝ,
      X.dolbeault c (u + r • v) = X.dolbeault c u + r • X.dolbeault c v := fun u hu v hv r => by
    have hw := E.add_mem hu (E.smul_mem r hv)
    rw [X.dolbeault_eq_add c (hd _ hw) (h0 _ hw), X.dolbeault_eq_add c (hd _ hu) (h0 _ hu),
      X.dolbeault_eq_add c (hd _ hv) (h0 _ hv), operator_add_smul c.form (hd _ hu) (hd _ hv) r,
      GaugeAnalysis.ComplexCobordism.isLinearMap_doubled.map_add,
      GaugeAnalysis.ComplexCobordism.isLinearMap_doubled.map_smul,
      X.complexField.isLinearMap_orderZero.map_add, X.complexField.isLinearMap_orderZero.map_smul]
    module
  refine ⟨E, hE, ⟨fun u v => ?_, fun r u => ?_⟩, fun u hu => ?_⟩
  · have h := key u u.2 v v.2 1
    rwa [one_smul ℝ v.1, one_smul ℝ (X.dolbeault c v)] at h
  · have h := key 0 E.zero_mem u u.2 r
    have h1 := key 0 E.zero_mem 0 E.zero_mem 1
    rw [one_smul ℝ (0 : FrameOneForm X.atlas), one_smul ℝ (X.dolbeault c 0), add_zero,
      left_eq_add] at h1
    rwa [zero_add, h1, zero_add] at h
  · refine ext_valueAt fun i z => ?_
    by_cases hz : z ∈ X.atlas.domain i
    · have h := X.complexField.dolbeault_oneFormI c.form u hz
      have h1 : ∀ v, (X.dolbeault c v).1 i z = (X.complexField.dolbeault c.form v).1 i z ∧
          (X.dolbeault c v).2 i z = (X.complexField.dolbeault c.form v).2 i z :=
        fun v => ⟨if_pos hz, if_pos hz⟩
      have h2 := X.complexField.valueI_congr (h1 u).1 (h1 u).2
      exact Prod.ext ((h1 _).1.trans (h.1.trans h2.1.symm)) ((h1 _).2.trans (h.2.trans h2.2.symm))
    · have h1 : ∀ v, (X.dolbeault c v).1 i z = (0 : FrameZeroForm X.atlas) i z ∧
          (X.dolbeault c v).2 i z = (0 : FrameTwoForm X.atlas) i z :=
        fun v => ⟨if_neg hz, if_neg hz⟩
      have h2 := X.complexField.valueI_congr (v' := 0) (h1 u).1 (h1 u).2
      have h3 : X.complexField.valueI 0 = 0 :=
        (IsLinearMap.mk' _ ⟨valueI_add X.complexField, valueI_smul X.complexField⟩).map_zero
      rw [h3] at h2
      exact Prod.ext ((h1 _).1.trans h2.1.symm) ((h1 _).2.trans h2.2.symm)

end FarTopology.Excision.CobordismData

end
