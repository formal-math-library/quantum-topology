/-
The representatives of the class `Θ` are the lowered curvatures of connections of type `(1, 0)`.
-/
import Canon.Lemmas.RozanskyWitten.TensorSpaces

/-!
# Representatives of `Θ`

* `RozanskyWitten.thetaInChart σ Γ a`: the lowered (1,1)-part of the curvature in the chart at
  `a`.
* `RozanskyWitten.isThetaRepresentative_iff`: a form represents `Θ` exactly when it is the
  lowered (1,1)-part of the curvature of some connection.
-/

open scoped Manifold ContDiff Topology
open Manifold Set
open Complex (I)

set_option maxSynthPendingDepth 3

noncomputable section

namespace RozanskyWitten

/-- Coordinate space of dimension `m`. -/
abbrev Coord (m : ℕ) : Type := EuclideanSpace ℂ (Fin m)

variable {m : ℕ}

theorem twoFormMatrix_injective :
    Function.Injective (twoFormMatrix : (Coord m [⋀^Fin 2]→L[ℂ] ℂ) → _) := by
  intro s t h
  refine ContinuousAlternatingMap.ext fun v => ?_
  have e : v = ![v 0, v 1] := by funext i; fin_cases i <;> rfl
  rw [e, twoForm_apply_eq, twoForm_apply_eq, h]

instance finiteDimensional_twoForms : FiniteDimensional ℂ (Coord m [⋀^Fin 2]→L[ℂ] ℂ) :=
  Module.Finite.of_injective
    ({ toFun := twoFormMatrix
       map_add' := fun _ _ => rfl
       map_smul' := fun _ _ => rfl } :
      (Coord m [⋀^Fin 2]→L[ℂ] ℂ) →ₗ[ℂ] Matrix (Fin m) (Fin m) ℂ) twoFormMatrix_injective

/-- Lowering the index as a function of the two-form. -/
def lowerIndexHom : (Coord m [⋀^Fin 2]→L[ℂ] ℂ) →L[ℂ]
    ((Coord m →L[ℂ] Coord m →L[ℂ] Coord m) →L[ℂ] CovariantTensor (Coord m) 3) :=
  LinearMap.toContinuousLinearMap
    { toFun := lowerIndex
      map_add' := fun s t => by
        ext R a
        simp
      map_smul' := fun c s => by
        ext R a
        simp }

@[simp]
theorem lowerIndexHom_apply (s : Coord m [⋀^Fin 2]→L[ℂ] ℂ) : lowerIndexHom s = lowerIndex s :=
  rfl

variable {E V : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedAddCommGroup V]
  [NormedSpace ℂ V]

/-- Evaluation of real linear maps at a vector is complex linear. -/
def evalAt (w : E) : (E →L[ℝ] V) →L[ℂ] V :=
  LinearMap.mkContinuous { toFun := fun L => L w, map_add' := fun _ _ => rfl,
                           map_smul' := fun _ _ => rfl } ‖w‖
    fun L => (L.le_opNorm w).trans_eq (mul_comm _ _)

@[simp]
theorem evalAt_apply (w : E) (L : E →L[ℝ] V) : evalAt w L = L w := rfl

variable {X : Type*} [TopologicalSpace X] [ChartedSpace (Coord m) X]
  [IsManifold 𝓘(ℂ, Coord m) ω X]
  {σ : (x : X) → TangentSpace 𝓘(ℂ, Coord m) x [⋀^Fin 2]→L[ℂ] ℂ}
  {Γ Γ' : X → Coord m →L[ℂ] Coord m →L[ℂ] Coord m}

variable (σ) in
/-- The lowered (1,1)-part of the curvature in the chart at `a`. -/
def thetaInChart (Γ : X → Coord m →L[ℂ] Coord m →L[ℂ] Coord m) (a : X) (z : Coord m) :
    Coord m →L[ℝ] CovariantTensor (Coord m) 3 :=
  ((lowerIndexHom (twoFormInChart a σ z)).restrictScalars ℝ).comp
    (dbarAt (christoffelInChart Γ a) z)

theorem thetaInChart_apply (a : X) (z u : Coord m) (v : Fin 3 → Coord m) :
    thetaInChart σ Γ a z u v =
      twoFormInChart a σ z ![v 0, dbarAt (christoffelInChart Γ a) z u (v 1) (v 2)] := rfl

theorem thetaInChart_I_smul (a : X) (z u : Coord m) :
    thetaInChart σ Γ a z (I • u) = -(I • thetaInChart σ Γ a z u) := by
  simp [thetaInChart, dbarAt, conjLinearPart_I_smul]

theorem contDiffAt_christoffel (hΓ : IsConnectionOneZero Γ) {a : X} {z : Coord m}
    (hz : z ∈ (extChartAt 𝓘(ℂ, Coord m) a).target) :
    ContDiffAt ℝ ∞ (christoffelInChart Γ a) z :=
  (hΓ a).contDiffAt ((isOpen_extChartAt_target a).mem_nhds hz)

theorem dbarAt_christoffel_eq_chartChange (hΓ : IsConnectionOneZero Γ) {a b : X} {z : Coord m}
    (hz : z ∈ chartOverlap (E := Coord m) a b) (u v w : Coord m) :
    dbarAt (christoffelInChart Γ a) z u v w = chartChangeDeriv b a (chartChange a b z)
      (dbarAt (christoffelInChart Γ b) (chartChange a b z) (chartChangeDeriv a b z u)
        (chartChangeDeriv a b z v) (chartChangeDeriv a b z w)) := by
  have hb := chartChange_mem_overlap hz
  have hCa := (contDiffAt_christoffel hΓ hz.1).differentiableAt (by simp)
  have hCb := (contDiffAt_christoffel hΓ hb.1).differentiableAt (by simp)
  have hg := (contDiffAt_chartChange hz).differentiableAt (by simp)
  have hJ := (contDiffAt_chartDeriv hz).differentiableAt (by simp)
  have hK := (contDiffAt_chartDeriv hb).differentiableAt (by simp)
  have hg2 : DifferentiableAt ℂ (fderiv ℂ (fderiv ℂ (chartChange a b))) z :=
    (((contDiffAt_chartChange hz).fderiv_right (m := ω) le_rfl).fderiv_right
      (m := ω) le_rfl).differentiableAt (by simp)
  let Ψ : Coord m × (Coord m →L[ℂ] Coord m →L[ℂ] Coord m) → Coord m := fun p =>
    chartChangeDeriv b a (chartChange a b p.1) (fderiv ℂ (fderiv ℂ (chartChange a b)) p.1 v w +
      p.2 (chartChangeDeriv a b p.1 v) (chartChangeDeriv a b p.1 w))
  have hfst : DifferentiableAt ℂ Prod.fst
      (z, christoffelInChart Γ b (chartChange a b z)) := differentiableAt_fst
  have hΨ : DifferentiableAt ℂ Ψ (z, christoffelInChart Γ b (chartChange a b z)) :=
    ((hK.comp z hg).comp _ hfst).clm_apply
      ((((hg2.comp _ hfst).clm_apply (differentiableAt_const v)).clm_apply
          (differentiableAt_const w)).add
        ((differentiableAt_snd.clm_apply ((hJ.comp _ hfst).clm_apply
            (differentiableAt_const v))).clm_apply
          ((hJ.comp _ hfst).clm_apply (differentiableAt_const w))))
  let A := fun v' w' : Coord m => (ContinuousLinearMap.apply ℂ (Coord m) w').comp
    (ContinuousLinearMap.apply ℂ (Coord m →L[ℂ] Coord m) v')
  have hL : ∀ c, Ψ (z, c) = Ψ (z, 0) + ((chartChangeDeriv b a (chartChange a b z)).comp
      (A (chartChangeDeriv a b z v) (chartChangeDeriv a b z w))) c := fun c => by
    simp [Ψ, A, map_add]
  have e : (fun y => christoffelInChart Γ a y v w) =ᶠ[𝓝 z]
      fun y => Ψ (y, christoffelInChart Γ b (chartChange a b y)) :=
    Filter.eventually_of_mem ((isOpen_chartOverlap a b).mem_nhds hz) fun y hy =>
      christoffelInChart_eq_chartChange Γ hy v w
  have h1 : dbarAt (fun y => christoffelInChart Γ a y v w) z u =
      dbarAt (christoffelInChart Γ a) z u v w := dbarAt_clm (A v w) hCa u
  rw [← h1, e.dbarAt_eq,
    dbarAt_param (Ψ := Ψ) (f := fun y => christoffelInChart Γ b (chartChange a b y)) _ hΨ hL
      (hCb.comp z (hg.restrictScalars ℝ)),
    dbarAt_comp_right hg hCb, fderiv_chartChange hz]
  rfl

theorem thetaInChart_eq_chartChange (hΓ : IsConnectionOneZero Γ) {a b : X} {z : Coord m}
    (hz : z ∈ chartOverlap (E := Coord m) a b) (u : Coord m) (v : Fin 3 → Coord m) :
    thetaInChart σ Γ a z u v = thetaInChart σ Γ b (chartChange a b z) (chartChangeDeriv a b z u)
      fun i => chartChangeDeriv a b z (v i) := by
  rw [thetaInChart_apply, thetaInChart_apply, twoFormInChart_eq_chartChange hz,
    dbarAt_christoffel_eq_chartChange hΓ hz]
  congr 1
  funext i
  fin_cases i
  · rfl
  · exact chartDeriv_inv' hz _

theorem thetaForm_eq (Γ : X → Coord m →L[ℂ] Coord m →L[ℂ] Coord m) :
    thetaForm σ Γ =
      oneTensorForm fun x => thetaInChart σ Γ x (extChartAt 𝓘(ℂ, Coord m) x x) := by
  funext x
  have e : (fun x => thetaInChart σ Γ x (extChartAt 𝓘(ℂ, Coord m) x x)) x =
      ((lowerIndex (show Coord m [⋀^Fin 2]→L[ℂ] ℂ from σ x)).restrictScalars ℝ).comp
        (dbarAt (christoffelInChart Γ x) (extChartAt 𝓘(ℂ, Coord m) x x)) := by
    simp only [thetaInChart, twoFormInChart_center]
    rfl
  refine ContinuousAlternatingMap.ext (M := Coord m) fun v => ?_
  show lowerIndex _ (antilinearPart _ v) = (fun x => thetaInChart σ Γ x _) x (v 0)
  rw [e, antilinearPart_ofSubsingleton]
  rfl

theorem slotFormInChart_theta (hΓ : IsConnectionOneZero Γ) {a : X} {z : Coord m}
    (hz : z ∈ (extChartAt 𝓘(ℂ, Coord m) a).target) :
    slotFormInChart a (fun x => thetaInChart σ Γ x (extChartAt 𝓘(ℂ, Coord m) x x)) z =
      thetaInChart σ Γ a z :=
  slotFormInChart_of_family (fun _ _ _ h u v => thetaInChart_eq_chartChange hΓ h u v) hz

theorem contDiffAt_thetaInChart (hσ : IsNondegenerateHolomorphicTwoForm σ)
    (hΓ : IsConnectionOneZero Γ) {a : X} {z : Coord m}
    (hz : z ∈ (extChartAt 𝓘(ℂ, Coord m) a).target) :
    ContDiffAt ℝ ∞ (thetaInChart σ Γ a) z := by
  have h1 : ContDiffAt ℝ ∞ (fun y => lowerIndexHom (twoFormInChart a σ y)) z :=
    ((lowerIndexHom.contDiff.contDiffAt.comp z
      (contDiffAt_twoFormInChart hσ hz)).restrict_scalars ℝ).of_le le_top
  have h2 := (contDiffOn_dbarAt (isOpen_extChartAt_target a) (hΓ a)).contDiffAt
    ((isOpen_extChartAt_target a).mem_nhds hz)
  exact ((ContinuousLinearMap.restrictScalarsL ℂ (Coord m →L[ℂ] Coord m →L[ℂ] Coord m)
    (CovariantTensor (Coord m) 3) ℝ ℝ).contDiff.contDiffAt.comp z h1).clm_comp h2

theorem contDiffOn_slotFormInChart_theta (hσ : IsNondegenerateHolomorphicTwoForm σ)
    (hΓ : IsConnectionOneZero Γ) (a : X) :
    ContDiffOn ℝ ∞
      (slotFormInChart a fun x => thetaInChart σ Γ x (extChartAt 𝓘(ℂ, Coord m) x x))
      (extChartAt 𝓘(ℂ, Coord m) a).target :=
  ContDiffOn.congr (fun _ hz => (contDiffAt_thetaInChart hσ hΓ hz).contDiffWithinAt)
    fun _ hz => slotFormInChart_theta hΓ hz

theorem differentiableAt_lowerPair (hσ : IsNondegenerateHolomorphicTwoForm σ) {a : X} {z : Coord m}
    (hz : z ∈ (extChartAt 𝓘(ℂ, Coord m) a).target)
    (c : Coord m →L[ℂ] Coord m →L[ℂ] Coord m) :
    DifferentiableAt ℂ (fun p : Coord m × (Coord m →L[ℂ] Coord m →L[ℂ] Coord m) =>
      lowerIndexHom (twoFormInChart a σ p.1) p.2) (z, c) := by
  have h : DifferentiableAt ℂ (fun y => lowerIndexHom (twoFormInChart a σ y)) z :=
    lowerIndexHom.differentiableAt.comp z
      ((contDiffAt_twoFormInChart hσ hz).differentiableAt (by simp))
  have hfst : DifferentiableAt ℂ (Prod.fst : Coord m × (Coord m →L[ℂ] Coord m →L[ℂ] Coord m) → _)
      (z, c) := differentiableAt_fst
  exact (DifferentiableAt.comp (z, c) h hfst).clm_apply differentiableAt_snd

/-- `∂̄` of the lowered curvature in a chart, through the second derivative of the symbols. -/
theorem dbarAt_thetaInChart (hσ : IsNondegenerateHolomorphicTwoForm σ)
    (hΓ : IsConnectionOneZero Γ) {a : X} {z : Coord m}
    (hz : z ∈ (extChartAt 𝓘(ℂ, Coord m) a).target) (u w : Coord m) :
    dbarAt (thetaInChart σ Γ a) z u w = lowerIndex (twoFormInChart a σ z)
      (dbarAt (fun y => dbarAt (christoffelInChart Γ a) y w) z u) := by
  have hθ := (contDiffAt_thetaInChart hσ hΓ hz).differentiableAt (by simp)
  refine (dbarAt_clm (evalAt w) hθ u).symm.trans ?_
  refine dbarAt_param (Ψ := fun p : Coord m × (Coord m →L[ℂ] Coord m →L[ℂ] Coord m) =>
    lowerIndexHom (twoFormInChart a σ p.1) p.2) _ ?_ (fun c => by simp) ?_ u
  · exact differentiableAt_lowerPair hσ hz _
  · exact differentiableAt_dbarAt_apply
      ((contDiffAt_christoffel hΓ hz).of_le (WithTop.coe_le_coe.2 le_top)) w

/-- The conjugate derivative of the lowered curvature is symmetric. -/
theorem dbarAt_thetaInChart_symm (hσ : IsNondegenerateHolomorphicTwoForm σ)
    (hΓ : IsConnectionOneZero Γ) {a : X} {z : Coord m}
    (hz : z ∈ (extChartAt 𝓘(ℂ, Coord m) a).target) (u w : Coord m) :
    dbarAt (thetaInChart σ Γ a) z u w = dbarAt (thetaInChart σ Γ a) z w u := by
  rw [dbarAt_thetaInChart hσ hΓ hz, dbarAt_thetaInChart hσ hΓ hz,
    dbarAt_dbarAt_symm ((contDiffAt_christoffel hΓ hz).of_le (WithTop.coe_le_coe.2 le_top))]

theorem isSmoothTensorForm_thetaForm (hσ : IsNondegenerateHolomorphicTwoForm σ)
    (hΓ : IsConnectionOneZero Γ) : IsSmoothTensorForm (thetaForm σ Γ) := by
  rw [thetaForm_eq]
  exact isSmoothTensorForm_oneTensorForm (fun x u => thetaInChart_I_smul ..)
    (contDiffOn_slotFormInChart_theta hσ hΓ)

theorem tensorDolbeault_thetaForm (hσ : IsNondegenerateHolomorphicTwoForm σ)
    (hΓ : IsConnectionOneZero Γ) :
    tensorDolbeault (thetaForm σ Γ) (isSmoothTensorForm_thetaForm hσ hΓ) = 0 := by
  suffices ∀ h : IsSmoothTensorForm (thetaForm σ Γ),
      tensorDolbeault (thetaForm σ Γ) h = 0 from this _
  rw [thetaForm_eq]
  intro h
  refine tensorDolbeault_oneTensorForm_eq_zero (fun a z hz u => ?_)
    (contDiffOn_slotFormInChart_theta hσ hΓ) (fun x u w => ?_) h
  · rw [slotFormInChart_theta hΓ hz, thetaInChart_I_smul]
  · rw [Filter.EventuallyEq.dbarAt_eq (Filter.eventually_of_mem
      ((isOpen_extChartAt_target (I := 𝓘(ℂ, Coord m)) x).mem_nhds (mem_extChartAt_target x))
      fun _ hy => slotFormInChart_theta hΓ hy)]
    exact dbarAt_thetaInChart_symm hσ hΓ (mem_extChartAt_target x) u w

theorem isThetaRepresentative_thetaForm (hσ : IsNondegenerateHolomorphicTwoForm σ)
    (hΓ : IsConnectionOneZero Γ) : IsThetaRepresentative σ (thetaForm σ Γ) := by
  have hψ : ∀ a : X, ContDiffOn ℝ ∞
      (tensorFieldInChart a fun _ : X => (0 : CovariantTensor (Coord m) 3))
      (extChartAt 𝓘(ℂ, Coord m) a).target := fun a =>
    (contDiffOn_const (c := (0 : CovariantTensor (Coord m) 3))).congr
      fun z _ => map_zero (tensorPullback 3 _)
  refine ⟨⟨isSmoothTensorForm_thetaForm hσ hΓ, tensorDolbeault_thetaForm hσ hΓ⟩, Γ,
    zeroTensorForm (fun _ => 0), hΓ, isSmoothTensorForm_zeroTensorForm hψ, ?_⟩
  · have h0 : ∀ x : X, dbarAt (tensorFieldInChart x fun _ : X => (0 : CovariantTensor (Coord m) 3))
        (extChartAt 𝓘(ℂ, Coord m) x x) = 0 := fun x => by
      refine (Filter.EventuallyEq.dbarAt_eq
        (g := fun _ : Coord m => (0 : CovariantTensor (Coord m) 3))
        (Filter.Eventually.of_forall fun z => ?_)).trans (dbarAt_const 0)
      exact map_zero (tensorPullback 3 _)
    rw [tensorDolbeault_zeroTensorForm]
    funext x
    refine ContinuousAlternatingMap.ext (M := Coord m) fun v => ?_
    show (show Coord m [⋀^Fin 1]→L[ℝ] CovariantTensor (Coord m) 3 from thetaForm σ Γ x) v =
      (show Coord m [⋀^Fin 1]→L[ℝ] CovariantTensor (Coord m) 3 from thetaForm σ Γ x) v +
        dbarAt _ _ (v 0)
    rw [h0]
    simp

theorem christoffelInChart_sub (Γ Γ' : X → Coord m →L[ℂ] Coord m →L[ℂ] Coord m) (a : X)
    (z u v : Coord m) :
    christoffelInChart Γ' a z u v - christoffelInChart Γ a z u v =
      tangentCoordChange 𝓘(ℂ, Coord m) ((extChartAt 𝓘(ℂ, Coord m) a).symm z) a
        ((extChartAt 𝓘(ℂ, Coord m) a).symm z)
        ((Γ' ((extChartAt 𝓘(ℂ, Coord m) a).symm z) - Γ ((extChartAt 𝓘(ℂ, Coord m) a).symm z))
          (chartChangeDeriv a ((extChartAt 𝓘(ℂ, Coord m) a).symm z) z u)
          (chartChangeDeriv a ((extChartAt 𝓘(ℂ, Coord m) a).symm z) z v)) := by
  rw [christoffelInChart_apply, christoffelInChart_apply, ← map_sub, sub_apply, sub_apply]
  congr 1
  abel

variable (σ) in
/-- The lowered difference of two families of Christoffel symbols, a tensor field. -/
def connectionDiff (Γ Γ' : X → Coord m →L[ℂ] Coord m →L[ℂ] Coord m) :
    X → CovariantTensor (Coord m) 3 := fun x =>
  lowerIndex (show Coord m [⋀^Fin 2]→L[ℂ] ℂ from σ x) (Γ' x - Γ x)

theorem tensorFieldInChart_connectionDiff {a : X} {z : Coord m}
    (hz : z ∈ (extChartAt 𝓘(ℂ, Coord m) a).target) :
    tensorFieldInChart a (connectionDiff σ Γ Γ') z =
      lowerIndex (twoFormInChart a σ z) (christoffelInChart Γ' a z - christoffelInChart Γ a z) := by
  ext v
  obtain ⟨x, hx⟩ : ∃ x, (extChartAt 𝓘(ℂ, Coord m) a).symm z = x := ⟨_, rfl⟩
  have h1 := christoffelInChart_sub Γ Γ' a z (v 1) (v 2)
  have h2 : ∀ w, chartChangeDeriv a x z (tangentCoordChange 𝓘(ℂ, Coord m) x a x w) = w := fun w => by
    have h := chartDeriv_inv' (mem_chartOverlap_self hz) w
    nth_rewrite 2 [chartChangeDeriv] at h
    rw [symm_chartChange (mem_chartOverlap_self hz)] at h
    exact hx ▸ h
  rw [lowerIndex_apply, twoFormInChart_apply, tensorFieldInChart_apply]
  show (show Coord m [⋀^Fin 2]→L[ℂ] ℂ from σ _) ![_, (Γ' _ - Γ _) _ _] = _
  congr 1
  funext i
  fin_cases i
  · rfl
  · show _ = chartChangeDeriv a _ z (christoffelInChart Γ' a z (v 1) (v 2) -
      christoffelInChart Γ a z (v 1) (v 2))
    rw [h1, hx, h2]
    rfl

theorem contDiffOn_connectionDiff (hσ : IsNondegenerateHolomorphicTwoForm σ)
    (hΓ : IsConnectionOneZero Γ) (hΓ' : IsConnectionOneZero Γ') (a : X) :
    ContDiffOn ℝ ∞ (tensorFieldInChart a (connectionDiff σ Γ Γ'))
      (extChartAt 𝓘(ℂ, Coord m) a).target := by
  refine ContDiffOn.congr (fun z hz => ContDiffAt.contDiffWithinAt ?_)
    fun z hz => tensorFieldInChart_connectionDiff hz
  have h1 : ContDiffAt ℝ ∞ (fun y => lowerIndexHom (twoFormInChart a σ y)) z :=
    ((lowerIndexHom.contDiff.contDiffAt.comp z
      (contDiffAt_twoFormInChart hσ hz)).restrict_scalars ℝ).of_le le_top
  exact ((ContinuousLinearMap.restrictScalarsL ℂ (Coord m →L[ℂ] Coord m →L[ℂ] Coord m)
      (CovariantTensor (Coord m) 3) ℝ ℝ).contDiff.contDiffAt.comp z h1).clm_apply
    ((contDiffAt_christoffel hΓ' hz).sub (contDiffAt_christoffel hΓ hz))

theorem dbarAt_connectionDiff (hσ : IsNondegenerateHolomorphicTwoForm σ)
    (hΓ : IsConnectionOneZero Γ) (hΓ' : IsConnectionOneZero Γ') {a : X} {z : Coord m}
    (hz : z ∈ (extChartAt 𝓘(ℂ, Coord m) a).target) :
    dbarAt (tensorFieldInChart a (connectionDiff σ Γ Γ')) z =
      thetaInChart σ Γ' a z - thetaInChart σ Γ a z := by
  have hC := (contDiffAt_christoffel hΓ hz).differentiableAt (by simp)
  have hC' := (contDiffAt_christoffel hΓ' hz).differentiableAt (by simp)
  ext1 u
  rw [Filter.EventuallyEq.dbarAt_eq (Filter.eventually_of_mem
    ((isOpen_extChartAt_target a).mem_nhds hz)
    fun y hy => tensorFieldInChart_connectionDiff (σ := σ) (Γ := Γ) (Γ' := Γ') hy)]
  refine (dbarAt_param (Ψ := fun p : Coord m × (Coord m →L[ℂ] Coord m →L[ℂ] Coord m) =>
    lowerIndexHom (twoFormInChart a σ p.1) p.2)
    (f := fun y => christoffelInChart Γ' a y - christoffelInChart Γ a y)
    (lowerIndex (twoFormInChart a σ z)) ?_ (fun c => by simp) (hC'.sub hC) u).trans ?_
  · exact differentiableAt_lowerPair hσ hz _
  · have e : dbarAt (fun y => christoffelInChart Γ' a y - christoffelInChart Γ a y) z u =
        dbarAt (christoffelInChart Γ' a) z u - dbarAt (christoffelInChart Γ a) z u := by
      simp only [dbarAt_apply, fderiv_fun_sub hC' hC, sub_apply]
      module
    rw [e, map_sub, sub_apply]
    rfl

/-- The curvatures of two connections differ by `∂̄` of the lowered difference. -/
theorem thetaForm_eq_add_tensorDolbeault (hσ : IsNondegenerateHolomorphicTwoForm σ)
    (hΓ : IsConnectionOneZero Γ) (hΓ' : IsConnectionOneZero Γ') :
    thetaForm σ Γ' =
      thetaForm σ Γ + tensorDolbeault (zeroTensorForm (connectionDiff σ Γ Γ'))
        (isSmoothTensorForm_zeroTensorForm (contDiffOn_connectionDiff hσ hΓ hΓ')) := by
  rw [thetaForm_eq, thetaForm_eq, tensorDolbeault_zeroTensorForm]
  funext x
  refine ContinuousAlternatingMap.ext (M := Coord m) fun v => ?_
  show thetaInChart σ Γ' x _ (v 0) = thetaInChart σ Γ x _ (v 0) + dbarAt _ _ (v 0)
  rw [dbarAt_connectionDiff hσ hΓ hΓ' (mem_extChartAt_target x), sub_apply, add_sub_cancel]

variable (σ) in
/-- A connection changed by a raised tensor field. -/
def addRaised (Γ : X → Coord m →L[ℂ] Coord m →L[ℂ] Coord m)
    (ψ : X → CovariantTensor (Coord m) 3) : X → Coord m →L[ℂ] Coord m →L[ℂ] Coord m := fun x =>
  Γ x + raiseIndex (bivectorInChart σ x (extChartAt 𝓘(ℂ, Coord m) x x)) (ψ x)

theorem connectionDiff_addRaised (hσ : IsNondegenerateHolomorphicTwoForm σ)
    (ψ : X → CovariantTensor (Coord m) 3) : connectionDiff σ Γ (addRaised σ Γ ψ) = ψ := by
  funext x
  have h := isUnit_det_twoFormInChart hσ (mem_extChartAt_target (I := 𝓘(ℂ, Coord m)) x)
  have := lowerIndex_raiseIndex h (ψ x)
  rw [connectionDiff, addRaised, add_sub_cancel_left]
  refine Eq.trans ?_ this
  congr 2
  exact (twoFormInChart_center x).symm

theorem contDiffAt_raiseIndex {n : WithTop ℕ∞} {z : Coord m}
    {π : Coord m → Fin m → Fin m → ℂ} {t : Coord m → CovariantTensor (Coord m) 3}
    (hπ : ContDiffAt ℝ n π z) (ht : ContDiffAt ℝ n t z) :
    ContDiffAt ℝ n (fun y => raiseIndex (π y) (t y)) z := by
  simp only [raiseIndex]
  refine ContDiffAt.sum fun q _ => ContDiffAt.sum fun p _ => ContDiffAt.sum fun a _ =>
    ContDiffAt.sum fun b _ => ?_
  refine ContDiffAt.fun_smul (ContDiffAt.mul ?_ ?_) contDiffAt_const
  · exact ((contDiff_apply_apply ℝ ℂ q p).contDiffAt).comp z hπ
  · exact ((ContinuousMultilinearMap.apply ℂ (fun _ : Fin 3 => Coord m) ℂ
      ![EuclideanSpace.single p (1 : ℂ), EuclideanSpace.single a (1 : ℂ),
        EuclideanSpace.single b (1 : ℂ)]).restrictScalars ℝ).contDiff.contDiffAt.comp z ht

theorem isConnectionOneZero_addRaised (hσ : IsNondegenerateHolomorphicTwoForm σ)
    (hΓ : IsConnectionOneZero Γ) {ψ : X → CovariantTensor (Coord m) 3}
    (hψ : ∀ a : X, ContDiffOn ℝ ∞ (tensorFieldInChart a ψ) (extChartAt 𝓘(ℂ, Coord m) a).target) :
    IsConnectionOneZero (addRaised σ Γ ψ) := by
  intro a
  rw [extChartAt_real_eq]
  refine ContDiffOn.congr
    (f := fun z => christoffelInChart Γ a z +
      raiseIndex (bivectorInChart σ a z) (tensorFieldInChart a ψ z))
    (fun z hz => ContDiffAt.contDiffWithinAt ?_) fun z hz => ?_
  · exact (contDiffAt_christoffel hΓ hz).add (contDiffAt_raiseIndex
      (((contDiffAt_bivectorInChart hσ hz).restrict_scalars ℝ).of_le le_top)
      ((hψ a).contDiffAt ((isOpen_extChartAt_target a).mem_nhds hz)))
  · have h := isUnit_det_twoFormInChart hσ hz
    refine eq_add_of_sub_eq' (lowerIndex_injective h ?_)
    rw [← tensorFieldInChart_connectionDiff hz, connectionDiff_addRaised hσ]
    exact (lowerIndex_raiseIndex h _).symm

/-- A form represents `Θ` exactly when it is the lowered (1,1)-part of the curvature of some
connection of type `(1, 0)`. -/
theorem isThetaRepresentative_iff (hσ : IsNondegenerateHolomorphicTwoForm σ)
    {Φ : (x : X) → TangentSpace 𝓘(ℝ, Coord m) x [⋀^Fin 1]→L[ℝ] CovariantTensor (Coord m) 3} :
    IsThetaRepresentative σ Φ ↔ ∃ Γ, IsConnectionOneZero Γ ∧ Φ = thetaForm σ Γ := by
  refine ⟨fun h => ?_, fun ⟨Γ, hΓ, e⟩ => e ▸ isThetaRepresentative_thetaForm hσ hΓ⟩
  obtain ⟨-, Γ, ψ, hΓ, hψ, rfl⟩ := h
  let ψ₀ : X → CovariantTensor (Coord m) 3 := fun x =>
    (show Coord m [⋀^Fin 0]→L[ℝ] CovariantTensor (Coord m) 3 from ψ x) 0
  have e : ψ = zeroTensorForm ψ₀ := by
    funext x
    refine ContinuousAlternatingMap.ext fun v => ?_
    show _ = (show Coord m [⋀^Fin 0]→L[ℝ] CovariantTensor (Coord m) 3 from ψ x) 0
    rw [Subsingleton.elim v 0]
    rfl
  have hψ₀ : ∀ a : X,
      ContDiffOn ℝ ∞ (tensorFieldInChart a ψ₀) (extChartAt 𝓘(ℂ, Coord m) a).target := fun a => by
    refine ((ContinuousAlternatingMap.apply ℝ (Coord m) (CovariantTensor (Coord m) 3)
      (0 : Fin 0 → Coord m)).contDiff.comp_contDiffOn (hψ.2 a)).congr fun z hz => ?_
    show _ = tensorFormInChart a ψ z 0
    rw [e, tensorFormInChart_zeroTensorForm ψ₀]
    rfl
  have h' := isConnectionOneZero_addRaised hσ hΓ hψ₀
  refine ⟨_, h', ?_⟩
  rw [thetaForm_eq_add_tensorDolbeault hσ hΓ h']
  congr 2
  rw [e, connectionDiff_addRaised hσ]

end RozanskyWitten

end
