/-
Smoothness of the complex structure on the smooth points of a complex scheme.
-/
import Canon.Lemmas.Manifold.DifferentialForm.LocalSmooth
import Canon.StatementNotions.ChernForm
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# The complex structure of the smooth points is smooth

The complex structure is determined by the differentials of the regular functions.  Where the
manifold is finite-dimensional, finitely many of them are jointly injective near a point, so the
complex structure is smooth.

## Main results

* `StatementNotions.IsComplexStructure.contDiffWithinAt_inChart`: the complex structure, read in the
  chart at a point, is smooth there.
-/

open AlgebraicGeometry CategoryTheory Scheme.ValuedPoints Set Filter
open scoped Manifold ContDiff Topology

noncomputable section

namespace StatementNotions

/-- A family of linear maps on a finite-dimensional space that separates vectors has a finite part
that does. -/
theorem exists_finset_injective {ι V F : Type*} [AddCommGroup V] [Module ℝ V]
    [FiniteDimensional ℝ V] [AddCommGroup F] [Module ℝ F] (L : ι → V →ₗ[ℝ] F)
    (hL : ∀ v, (∀ i, L i v = 0) → v = 0) :
    ∃ s : Finset ι, ∀ v, (∀ i ∈ s, L i v = 0) → v = 0 := by
  classical
  obtain ⟨_, ⟨s, rfl⟩, hs⟩ := (wellFounded_lt (α := Submodule ℝ V)).has_min
    (range fun s : Finset ι => ⨅ i ∈ s, LinearMap.ker (L i)) (range_nonempty _)
  refine ⟨s, fun v hv => hL v fun i => by_contra fun h => ?_⟩
  have hv' : v ∈ ⨅ i ∈ s, LinearMap.ker (L i) := by simpa using hv
  refine hs _ ⟨insert i s, rfl⟩
    (lt_of_le_of_ne (biInf_mono fun _ => Finset.mem_insert_of_mem) fun e => h ?_)
  have := e.ge hv'
  simp only [Finset.iInf_insert, Submodule.mem_inf, LinearMap.mem_ker] at this
  exact this.1

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {X : Over (Spec (CommRingCat.of ℂ))} {j : M → analyticPoints X}
  {J : ∀ x : M, TangentSpace I x →L[ℝ] TangentSpace I x}

/-- The derivative of a map read in the chart at `x`, by its differential. -/
theorem fderivWithin_comp_extChartAt_symm [IsManifold I ∞ M] {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] {f : M → F} {x : M} {z : E} (hz : z ∈ (extChartAt I x).target)
    (hf : MDifferentiableAt I 𝓘(ℝ, F) f ((extChartAt I x).symm z)) (v : E) :
    fderivWithin ℝ (f ∘ (extChartAt I x).symm) (range I) z v =
      (mfderiv I 𝓘(ℝ, F) f ((extChartAt I x).symm z) (tangentCoordChange I x
        ((extChartAt I x).symm z) ((extChartAt I x).symm z) v) : F) := by
  have h := Manifold.fderivWithin_writtenInExtChartAt (I' := 𝓘(ℝ, F)) (x₀ := x) hz
    (by rw [extChartAt_model_space_eq_id]; trivial) hf
  have h1 : writtenInExtChartAt I 𝓘(ℝ, F) x f = f ∘ (extChartAt I x).symm := by
    funext w; simp only [writtenInExtChartAt, extChartAt_model_space_eq_id]; rfl
  rw [h1] at h
  rw [h]
  simp only [ContinuousLinearMap.comp_apply]
  exact tangentCoordChange_self (I := 𝓘(ℝ, F)) (by simp)

/-- The coordinate changes of tangent vectors to the chart at `x` and back cancel. -/
theorem tangentCoordChange_tangentCoordChange [IsManifold I 1 M] {x y : M}
    (hy : y ∈ (extChartAt I x).source) (v : E) :
    tangentCoordChange I x y y (tangentCoordChange I y x y v) = v := by
  rw [tangentCoordChange_comp ⟨⟨mem_extChartAt_source _, hy⟩, mem_extChartAt_source _⟩,
    tangentCoordChange_self (mem_extChartAt_source _)]

/-- The endomorphisms `J` of the tangent spaces, read in the chart at `x`. -/
def inChart [IsManifold I 1 M] (J : ∀ x : M, TangentSpace I x →L[ℝ] TangentSpace I x) (x : M)
    (z : E) : E →L[ℝ] E :=
  let y := (extChartAt I x).symm z
  (tangentCoordChange I y x y).comp
    ((show E →L[ℝ] E from J y).comp (tangentCoordChange I x y y))

namespace IsComplexStructure

/-- The points over a Zariski open set form an open set. -/
theorem isOpen_pointsOver (h : IsComplexStructure I j J) (W : X.left.Opens) :
    IsOpen (pointsOver j W) := by
  have hW : IsOpen {p : analyticPoints X | ⊤ ≤ p.1 ⁻¹ᵁ W} :=
    TopologicalSpace.isOpen_generateFrom_of_mem ⟨W, 0, univ, isOpen_univ, by
      ext p; exact ⟨fun h => ⟨h, trivial⟩, fun ⟨h, _⟩ => h⟩⟩
  exact hW.preimage h.1.continuous

/-- A regular function is smooth at the points of its open set. -/
theorem contMDiffAt (h : IsComplexStructure I j J) {W : X.left.Opens} (f : Γ(X.left, W)) {x : M}
    (hx : x ∈ pointsOver j W) : ContMDiffAt I 𝓘(ℝ, ℂ) ∞ (fun y => evalOrZero f (j y)) x :=
  ((h.2.1 f).1 x hx).contMDiffAt ((h.isOpen_pointsOver W).mem_nhds hx)

/-- The complex structure, read in the chart at a point, is smooth there. -/
theorem contDiffWithinAt_inChart [IsManifold I ∞ M] [FiniteDimensional ℝ E]
    (h : IsComplexStructure I j J) (x : M) :
    ContDiffWithinAt ℝ ∞ (inChart J x) (range I) (extChartAt I x x) := by
  obtain ⟨s, hs⟩ := exists_finset_injective (V := E)
    (ι := {f : Σ W : X.left.Opens, Γ(X.left, W) // x ∈ pointsOver j f.1})
    (fun f => (show E →L[ℝ] ℂ from mvfderiv I (regularFunction j f.1.2) x).toLinearMap)
    fun v hv => h.2.2 x v fun {W} f hf => hv ⟨⟨W, f⟩, hf⟩
  let F (y : M) (f : s) : ℂ := evalOrZero f.1.1.2 (j y)
  have hU : ∀ᶠ y in 𝓝 x, ∀ f : s, y ∈ pointsOver j f.1.1.1 :=
    eventually_all.2 fun f => (h.isOpen_pointsOver _).mem_nhds f.1.2
  have hF {y : M} (hy : ∀ f : s, y ∈ pointsOver j f.1.1.1) :
      ContMDiffAt I 𝓘(ℝ, s → ℂ) ∞ F y := contMDiffAt_pi_space.2 fun f => h.contMDiffAt _ (hy f)
  have hFd {y : M} (hy : ∀ f : s, y ∈ pointsOver j f.1.1.1) (f : s) (v : E) :
      (mfderiv I 𝓘(ℝ, s → ℂ) F y v : s → ℂ) f = mvfderiv I (regularFunction j f.1.1.2) y v := by
    have := ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : s => ℂ)
      f).hasFDerivAt.hasMFDerivAt.comp y
        ((hF hy).mdifferentiableAt (by simp)).hasMFDerivAt).mfderiv
    exact (congrArg (fun L : E →L[ℝ] ℂ => L v) this).symm
  let D := fderivWithin ℝ (F ∘ (extChartAt I x).symm) (range I)
  have hx := hU.self_of_nhds
  have hx₀ := mem_extChartAt_target (I := I) x
  have hD : ContDiffWithinAt ℝ ∞ D (range I) (extChartAt I x x) :=
    (contMDiffAt_iff.1 (hF hx)).2.fderivWithin_right I.uniqueDiffOn (by simp) (mem_range_self _)
  have hDv {z : E} (hz : z ∈ (extChartAt I x).target)
      (hy : ∀ f : s, (extChartAt I x).symm z ∈ pointsOver j f.1.1.1) (v : E) (f : s) :
      D z v f = mvfderiv I (regularFunction j f.1.1.2) ((extChartAt I x).symm z)
        (tangentCoordChange I x ((extChartAt I x).symm z) ((extChartAt I x).symm z) v) := by
    rw [fderivWithin_comp_extChartAt_symm hz ((hF hy).mdifferentiableAt (by simp)), hFd hy]
  have hsymm : (extChartAt I x).symm (extChartAt I x x) = x := extChartAt_to_inv x
  obtain ⟨R, hR⟩ := (D (extChartAt I x x)).toLinearMap.exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot'.2 fun v hv => hs v fun f hf => by
      have := (hDv hx₀ (by rwa [hsymm]) v ⟨f, hf⟩).symm.trans (congrFun hv _)
      rw [hsymm] at this
      rwa [tangentCoordChange_self (mem_extChartAt_source x)] at this)
  let A (z : E) : E →L[ℝ] E := R.toContinuousLinearMap.comp (D z)
  have hA₁ : A (extChartAt I x x) = 1 := by
    ext v
    exact LinearMap.congr_fun hR v
  have hA : ContDiffWithinAt ℝ ∞ A (range I) (extChartAt I x x) :=
    contDiffWithinAt_const.clm_comp hD
  let B (z : E) : E →L[ℝ] E := R.toContinuousLinearMap.comp
    (((Complex.I • ContinuousLinearMap.id ℂ (s → ℂ)).restrictScalars ℝ).comp (D z))
  have hB : ContDiffWithinAt ℝ ∞ B (range I) (extChartAt I x x) :=
    contDiffWithinAt_const.clm_comp (contDiffWithinAt_const.clm_comp hD)
  have hc : ContinuousWithinAt (extChartAt I x).symm (range I) (extChartAt I x x) :=
    (continuousOn_extChartAt_symm x _ hx₀).mono_of_mem_nhdsWithin
      (extChartAt_target_mem_nhdsWithin x)
  have hAB : inChart J x =ᶠ[𝓝[range I] extChartAt I x x] fun z => Ring.inverse (A z) * B z := by
    filter_upwards [extChartAt_target_mem_nhdsWithin x,
      hc.eventually (by rwa [hsymm]), hA.continuousWithinAt.eventually
        (Units.isOpen.mem_nhds (by rw [hA₁]; exact isUnit_one))] with z hz hy hu
    have hAJ : A z * inChart J x z = B z := by
      ext v
      refine congrArg R (funext fun f => ?_)
      refine (hDv hz hy _ f).trans ((congrArg _ (tangentCoordChange_tangentCoordChange
        ((extChartAt I x).map_target hz) _)).trans ?_)
      exact ((h.2.1 _).2 _ (hy f) _).trans (congrArg _ (hDv hz hy v f).symm)
    rw [← hAJ, ← mul_assoc, Ring.inverse_mul_cancel _ hu, one_mul]
  obtain ⟨u, hu⟩ : IsUnit (A (extChartAt I x x)) := hA₁ ▸ isUnit_one
  refine ContDiffWithinAt.congr_of_eventuallyEq ?_ hAB (hAB.self_of_nhdsWithin (mem_range_self _))
  exact ((hu ▸ contDiffAt_ringInverse ℝ u).comp_contDiffWithinAt _ hA).clm_comp hB

end IsComplexStructure

end StatementNotions
