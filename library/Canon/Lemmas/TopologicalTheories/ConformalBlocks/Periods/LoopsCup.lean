/-
The integral of the product of two closed one-forms on a surface as a cup product of periods.
-/
import Canon.Lemmas.Bordism.FundamentalClass
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Periods.Loops
import Canon.Lemmas.Manifold.DifferentialForm.FunctionWedge
import Canon.Lemmas.Manifold.Integral.SmoothFundamentalCycle
import Canon.Manifold.Integral
import Mathlib.Geometry.Manifold.BumpFunction

/-!
# Products of closed one-forms

For a real bilinear pairing `B` of the complex numbers the two-form `B(θ ∧ θ')` of two closed
one-forms on a closed oriented surface is smooth, and its integral is the value on every
fundamental cycle of the cup product of the period cochains under `B`.

## Main definitions

* `FarTopology.ConformalBlocks.fieldWedge`: the two-form.

## Main results

* `FarTopology.ConformalBlocks.integral_fieldWedge_eq_linearCombination`: the cup product.
-/

open AlgebraicTopology BordismB Set Filter
open scoped Manifold ContDiff Topology

noncomputable section

namespace FarTopology.ConformalBlocks

section Forms

variable {X : Type} [TopologicalSpace X] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) X]

/-- A one-form as a field of alternating maps of degree one. -/
def fieldForm (θ : CovectorField X) : (x : X) → TangentSpace (𝓡 2) x [⋀^Fin 1]→L[ℝ] ℂ :=
  fun x => ContinuousAlternatingMap.ofSubsingleton ℝ (TangentSpace (𝓡 2) x) ℂ (0 : Fin 1) (θ x)

/-- The two-form `B(θ ∧ θ')` of two one-forms. -/
def fieldWedge (B : ℂ →L[ℝ] ℂ →L[ℝ] ℝ) (θ θ' : CovectorField X) :
    (x : X) → TangentSpace (𝓡 2) x [⋀^Fin 2]→L[ℝ] ℝ :=
  Manifold.wedgeOne (𝓡 2) B (fieldForm θ) (fieldForm θ')

/-- The product of two linear forms on two vectors. -/
theorem wedgeOneAt_ofSubsingleton {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (B : ℂ →L[ℝ] ℂ →L[ℝ] ℝ) (a b : E →L[ℝ] ℂ) (v w : E) :
    Manifold.wedgeOneAt B (ContinuousAlternatingMap.ofSubsingleton ℝ E ℂ (0 : Fin 1) a)
        (ContinuousAlternatingMap.ofSubsingleton ℝ E ℂ (0 : Fin 1) b) ![v, w] =
      B (a v) (b w) - B (a w) (b v) := by
  unfold Manifold.wedgeOneAt
  rw [ContinuousAlternatingMap.alternatizeUncurryFin_wedge_apply_one]
  simp

/-- The values of the two-form. -/
theorem fieldWedge_apply (B : ℂ →L[ℝ] ℂ →L[ℝ] ℝ) (θ θ' : CovectorField X) (x : X)
    (u : Fin 2 → TangentSpace (𝓡 2) x) :
    fieldWedge B θ θ' x u = B (θ x (u 0)) (θ' x (u 1)) - B (θ x (u 1)) (θ' x (u 0)) := by
  have hu : u = ![u 0, u 1] := funext fun i => by fin_cases i <;> rfl
  conv_lhs => rw [hu]
  exact wedgeOneAt_ofSubsingleton (E := EuclideanSpace ℝ (Fin 2)) B (θ x) (θ' x) (u 0) (u 1)

variable [T2Space X] [IsManifold (𝓡 2) ∞ X]

/-- A closed one-form is a smooth form of degree one. -/
theorem isSmoothForm_fieldForm {θ : CovectorField X} (h : IsClosedField θ) :
    Manifold.IsSmoothForm (𝓡 2) (fieldForm θ) := by
  refine Manifold.isSmoothForm_of_forall_contDiffWithinAt fun x => ?_
  obtain ⟨U, f, hxU, hf⟩ := h x
  obtain ⟨χ, hχ, -⟩ := (SmoothBumpFunction.nhds_basis_tsupport (I := 𝓡 2) x).mem_iff.1
    (hf.isOpen.mem_nhds hxU) |>.imp fun χ hχ => (⟨hχ.2, trivial⟩ : _ ∧ True)
  set F : X → ℂ := fun y => χ y • f y
  have hF : ContMDiff (𝓡 2) 𝓘(ℝ, ℂ) ∞ F := contMDiff_of_tsupport fun y hy =>
    (χ.contMDiff.contMDiffAt).smul
      (hf.smooth.contMDiffAt (hf.isOpen.mem_nhds (hχ (tsupport_smul_subset_left _ _ hy))))
  set η : (y : X) → TangentSpace (𝓡 2) y [⋀^Fin 1]→L[ℝ] ℂ := Manifold.extDeriv (𝓡 2)
    fun y => ContinuousAlternatingMap.constOfIsEmpty ℝ (TangentSpace (𝓡 2) y) (Fin 0) (F y)
  have hη : Manifold.IsSmoothForm (𝓡 2) η :=
    ((Manifold.isSmoothForm_constOfIsEmpty_iff F).2 hF).extDeriv
  have hev : ∀ᶠ y in 𝓝 x, fieldForm θ y = η y := by
    filter_upwards [χ.eventuallyEq_one.eventuallyEq_nhds, hf.isOpen.mem_nhds hxU] with y hy hyU
    refine ContinuousAlternatingMap.ext fun v => ?_
    rw [show v = ![v 0] from funext fun i => by fin_cases i; rfl]
    refine Eq.trans ?_ (Manifold.extDeriv_constOfIsEmpty_apply F y
      ((hF y).mdifferentiableAt (by simp)) (v 0)).symm
    have e : F =ᶠ[𝓝 y] f := hy.mono fun z hz => by simp [F, hz]
    rw [e.mfderiv_eq]
    exact congrArg (fun φ : TangentSpace (𝓡 2) y →L[ℝ] ℂ => φ (v 0)) (hf.eq_differential y hyU)
  have hev' : Manifold.formInChartB (𝓡 2) x (fieldForm θ)
      =ᶠ[𝓝[range (𝓡 2)] (extChartAt (𝓡 2) x x)] Manifold.formInChartB (𝓡 2) x η := by
    have ht : Tendsto (extChartAt (𝓡 2) x).symm (𝓝[range (𝓡 2)] (extChartAt (𝓡 2) x x)) (𝓝 x) := by
      have := (continuousAt_extChartAt_symm (I := 𝓡 2) x).tendsto
      rw [extChartAt_to_inv] at this
      exact this.mono_left nhdsWithin_le_nhds
    filter_upwards [ht.eventually hev] with z hz
    simp only [Manifold.formInChartB, hz]
  exact (hη.contDiffWithinAt x).congr_of_eventuallyEq hev'
    (hev'.self_of_nhdsWithin (mem_range_self _))

/-- The two-form of two closed one-forms is smooth. -/
theorem isSmoothForm_fieldWedge (B : ℂ →L[ℝ] ℂ →L[ℝ] ℝ) {θ θ' : CovectorField X}
    (h : IsClosedField θ) (h' : IsClosedField θ') :
    Manifold.IsSmoothForm (𝓡 2) (fieldWedge B θ θ') :=
  (isSmoothForm_fieldForm h).wedgeOne B (isSmoothForm_fieldForm h')

omit [T2Space X] in
/-- The periods of two closed forms pair to their two-form. -/
theorem isPeriodPairing_fieldWedge [CompactSpace X] (B : ℂ →L[ℝ] ℂ →L[ℝ] ℝ)
    {θ θ' : CovectorField X} (h : IsClosedField θ) (h' : IsClosedField θ') :
    Manifold.IsPeriodPairing (IM := 𝓡 2) (PathTransport.trivial X Unit) (1 : Unit →* ℂ →L[ℝ] ℂ) B
      (fieldWedge B θ θ') (fun {_ _} p => (h.periods.toFun p).toAdd)
      (fun {_ _} p => (h'.periods.toFun p).toAdd) where
  invariant _ _ _ := rfl
  homotopic hp := ⟨congrArg _ (h.periods.map_homotopic hp),
    congrArg _ (h'.periods.map_homotopic hp)⟩
  trans p p' := ⟨congrArg Multiplicative.toAdd (h.periods.map_trans p p'),
    congrArg Multiplicative.toAdd (h'.periods.map_trans p p')⟩
  exists_local y := by
    obtain ⟨U, f, hyU, hf⟩ := h y
    obtain ⟨V, g, hyV, hg⟩ := h' y
    have hU := hf.mono (hf.isOpen.inter hg.isOpen) inter_subset_left
    have hV := hg.mono (hf.isOpen.inter hg.isOpen) inter_subset_right
    refine ⟨U ∩ V, fun _ => (), f, g, hU.isOpen, ⟨hyU, hyV⟩, hU.smooth, hV.smooth,
      fun p hp => ⟨h.toAdd_periods_eq_sub hU p hp, h'.toAdd_periods_eq_sub hV p hp⟩,
      fun x hx u => ?_⟩
    rw [fieldWedge_apply, hU.eq_differential x hx, hV.eq_differential x hx]
    rfl

end Forms

section Cup

/-- A real bilinear pairing of the complex numbers as an additive pairing. -/
def additivePairing (B : ℂ →L[ℝ] ℂ →L[ℝ] ℝ) : ℂ →ₗ[ℤ] ℂ →ₗ[ℤ] ℝ :=
  LinearMap.mk₂ ℤ (fun u v => B u v) (fun u u' v => by simp)
    (fun n u v => by rw [map_zsmul]; rfl) (fun u v v' => map_add _ _ _)
    (fun n u v => map_zsmul _ _ _)

/-- The value of the additive pairing. -/
@[simp] theorem additivePairing_apply (B : ℂ →L[ℝ] ℂ →L[ℝ] ℝ) (u v : ℂ) :
    additivePairing B u v = B u v :=
  rfl

variable {S : BordismB.ClosedOrientedManifold 2} {θ θ' : CovectorField S.carrier}

/-- **The cup product formula**: the integral of `B(θ ∧ θ')` is the value on a fundamental cycle
of the cup product of the periods under `B`. -/
theorem integral_fieldWedge_eq_linearCombination (B : ℂ →L[ℝ] ℂ →L[ℝ] ℝ) (h : IsClosedField θ)
    (h' : IsClosedField θ') {μ : singularChain S.carrier 2}
    (hμ : Manifold.IsFundamentalCycle S.orientation μ) :
    Manifold.integral (𝓡 2) S.orientation (fieldWedge B θ θ') =
      Finsupp.linearCombination ℤ (cochainCup (additivePairing B) 1 1
        (h.periodCocycle : singularCochain S.carrier ℂ 1)
        (h'.periodCocycle : singularCochain S.carrier ℂ 1)) μ := by
  rcases isEmpty_or_nonempty S.carrier with he | he
  · have : IsEmpty ((TopCat.toSSet.obj (TopCat.of S.carrier)).obj
        (Opposite.op (SimplexCategory.mk 2))) :=
      ⟨fun σ => he.false (SingularSimplex.toMap σ (stdSimplex.vertex 0))⟩
    rw [Subsingleton.elim μ 0, map_zero, Manifold.integral]
    simp [finsum_of_isEmpty]
  have : IsManifold (𝓡 2) 1 S.carrier := IsManifold.of_le (n := ∞) (by simp)
  obtain ⟨z, hzb, hz, hint⟩ :=
    Manifold.exists_isFundamentalCycle_integral_eq (m := 1) S.orientation
  let φ : singularCocyclesB ℤ S.carrier ℝ 2 :=
    ⟨_, cochainCup_mem_singularCocycles (additivePairing B) h.periodCocycle.2 h'.periodCocycle.2⟩
  have e : Finsupp.linearCombination ℤ (φ : singularCochain S.carrier ℝ 2) μ =
      Finsupp.linearCombination ℤ (φ : singularCochain S.carrier ℝ 2)
        (Manifold.toSingularChain 2 z) :=
    (S.kronecker_mk_fundamentalClass φ hμ).symm.trans (S.kronecker_mk_fundamentalClass φ hz)
  refine Eq.trans ?_ e.symm
  rw [hint _ (isSmoothForm_fieldWedge B h h'),
    (isPeriodPairing_fieldWedge B h h').chainIntegral_eq_cup z hzb, Manifold.toSingularChain,
    Finsupp.lmapDomain_apply, Finsupp.linearCombination_mapDomain]
  congr 2
  funext σ
  refine (Manifold.SmoothSimplex.periodCup_eq_vertexPath (PathTransport.trivial S.carrier Unit) 1 B
    (fun {_ _} p => (h.periods.toFun p).toAdd) (fun {_ _} p => (h'.periods.toFun p).toAdd)
    σ).trans ?_
  have hf : frontFace 1 (1 + 1) = SimplexCategory.δ 2 := by ext i; fin_cases i <;> rfl
  have hb : backFace 1 (1 + 1) = SimplexCategory.δ 0 := by ext i; fin_cases i <;> rfl
  change B (h.periods.edgeValue σ.toSingular 0 1).toAdd
      (h'.periods.edgeValue σ.toSingular 1 2).toAdd =
    B (h.periods.edgeValue ((TopCat.toSSet.obj (TopCat.of S.carrier)).map
        (frontFace 1 (1 + 1)).op σ.toSingular) 0 1).toAdd
      (h'.periods.edgeValue ((TopCat.toSSet.obj (TopCat.of S.carrier)).map
        (backFace 1 (1 + 1)).op σ.toSingular) 0 1).toAdd
  have ef := h.periods.edgeValue_δ σ.toSingular 2 0 1
  have eb := h'.periods.edgeValue_δ σ.toSingular 0 0 1
  rw [hf, hb]
  exact congrArg₂ (fun u v : Multiplicative ℂ => B u.toAdd v.toAdd) ef.symm eb.symm

end Cup

end FarTopology.ConformalBlocks

end
