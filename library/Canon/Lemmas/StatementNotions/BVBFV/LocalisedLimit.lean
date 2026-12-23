/-
The limit at an edge of a localised change of a propagator.
-/
import Canon.Lemmas.FieldTheory.BVBFV.Interacting.SeamMonomial
import Canon.Lemmas.FieldTheory.BVBFV.Stokes.ConfigurationDifferential
import Canon.Lemmas.Manifold.DifferentialForm.FunctionForm
import Canon.Lemmas.QuantisationTheory.BVBFV.GaugeChange.MarkedEdge.InteriorLimit
import Canon.Lemmas.QuantisationTheory.BVBFV.SeamKernels.PieceForm

/-!
# The limit of a localised change at an edge

When the ends of an edge collapse at an interior point `p`, the form `d (f θ)`, for a function `f`
of the first point, tends to `f p` times the limit of `dθ` plus the product of `df` at `p`, a
one-form of the base point, with the limit of `θ`.

## Main definitions

* `StatementNotions.BVBFV.baseTimesEdge`: a one-form of the base point times the form of an edge.

## Main results

* `StatementNotions.BVBFV.wedgeValue_cons_one`: a one-form in front of a product.
* `StatementNotions.BVBFV.isClusterEdgeLimit_extDeriv_smul`: **the limit.**

This file contains lemmas and auxiliary definitions only.
-/

open Set Filter Function
open scoped Manifold ContDiff Topology
open BVBFV QuantisationTheory.BVBFV

set_option maxSynthPendingDepth 3

noncomputable section

namespace StatementNotions.BVBFV

section Algebra

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- A one-form in front of a product: its values on each vector times those of the product on the
others. -/
theorem wedgeValue_cons_one (a : V [⋀^Fin 1]→L[ℝ] ℝ) (l : List (HomForm V)) {N : ℕ}
    (v : Fin (N + 1) → V) :
    wedgeValue (⟨1, a⟩ :: l) v =
      ∑ i : Fin (N + 1), (-1) ^ i.1 * (a (fun _ => v i) * wedgeValue l (i.removeNth v)) := by
  by_cases h : degreeSum l = N
  · obtain ⟨a, rfl⟩ := (ContinuousAlternatingMap.ofSubsingleton ℝ V ℝ (0 : Fin 1)).surjective a
    rw [wedgeValue_cons_wedgeForm _ _ h (Nat.add_comm 1 N), ← alternatizeUncurryFin_smulRight,
      ContinuousAlternatingMap.alternatizeUncurryFin_apply]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp [wedgeForm_apply]
  · rw [wedgeValue_of_degreeSum_ne (by simp only [degreeSum]; omega)]
    exact (Finset.sum_eq_zero fun i _ => by
      rw [wedgeValue_of_degreeSum_ne h, mul_zero, mul_zero]).symm

/-- The product of a one-form and another form is continuous in both. -/
theorem continuous_wedgeForm_pair (q : ℕ) :
    Continuous fun x : (V [⋀^Fin 1]→L[ℝ] ℝ) × (V [⋀^Fin q]→L[ℝ] ℝ) =>
      wedgeForm (q + 1) [⟨1, x.1⟩, ⟨q, x.2⟩] := by
  have h := contDiffOn_wedgeForm (X := (V [⋀^Fin 1]→L[ℝ] ℝ) × (V [⋀^Fin q]→L[ℝ] ℝ)) (s := univ)
    (m := 0) (J := Bool) (fun b => bif b then 1 else q)
    (fun b => match b with
      | true => Prod.fst
      | false => Prod.snd) (N := q + 1) [true, false] fun b _ => by
        cases b
        · exact contDiffOn_snd
        · exact contDiffOn_fst
  exact continuousOn_univ.1 h.continuousOn

end Algebra

section Edge

variable {n q j : ℕ} (a : EuclideanSpace ℝ (Fin (n + 1)) [⋀^Fin 1]→L[ℝ] ℝ)
  (μ : EuclideanSpace ℝ (Fin (n + 1)) →
    (EuclideanSpace ℝ (Fin (n + 1)) × EuclideanSpace ℝ (Fin (n + 1))) [⋀^Fin q]→L[ℝ] ℝ)

/-- A one-form `a` of the base point times the form of an edge. -/
def baseTimesEdge : EuclideanSpace ℝ (Fin (n + 1)) →
    (EuclideanSpace ℝ (Fin (n + 1)) × EuclideanSpace ℝ (Fin (n + 1))) [⋀^Fin (q + 1)]→L[ℝ] ℝ :=
  fun w => wedgeForm (q + 1)
    [⟨1, a.compContinuousLinearMap (ContinuousLinearMap.fst ℝ _ _)⟩, ⟨q, μ w⟩]

/-- The product in the coordinates of a cluster. -/
theorem edgeTerm_baseTimesEdge (ε : ℝ) (u : ConfigurationVector n j 1)
    (e : Fin (j + 2) × Fin (j + 2)) :
    edgeTerm (baseTimesEdge a μ) ε u e = wedgeForm (q + 1)
      [⟨1, a.compContinuousLinearMap (ContinuousLinearMap.fst ℝ _ _)⟩, ⟨q, edgeTerm μ ε u e⟩] :=
  (wedgeForm_map_compContinuousLinearMap (interiorEdgeDeriv e.1 e.2) (q + 1)
    [⟨1, a.compContinuousLinearMap (ContinuousLinearMap.fst ℝ _ _)⟩,
      ⟨q, μ (interiorRelative ε u e.2 - interiorRelative ε u e.1)⟩]).symm

/-- At small positive scales two points of a collapse with distinct relative positions are
distinct. -/
theorem eventually_interiorPoints_ne {P : PolarisedManifold n} {p : P.M}
    (hp : (𝓡∂ (n + 1)).IsInteriorPoint p) {ε : ℝ} {u : ConfigurationVector n j 1}
    {v w : Fin (j + 2)} (hvw : interiorRelative ε u v ≠ interiorRelative ε u w) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), interiorPoints p ε t (0, u) v ≠ interiorPoints p ε t (0, u) w := by
  filter_upwards [(eventually_interiorPosition hp ε u).filter_mono nhdsWithin_le_nhds,
    self_mem_nhdsWithin] with t ht (ht0 : 0 < t) h
  simp only [interiorPoints, add_zero] at h
  have h' := (extChartAt (𝓡∂ (n + 1)) p).symm.injOn (ht v).1 (ht w).1 h
  exact hvw (smul_right_injective _ ht0.ne' (add_left_cancel h'))

end Edge

variable {m : ℕ} {P : PolarisedManifold (m + 1)} {θ : P.PairForm m} {f : P.M → ℝ}

/-- The Leibniz rule for a function of the first point, at distinct points. -/
theorem extDeriv_fst_smul (hθ : IsSmoothOnTwoPoints P θ)
    (hf : ContMDiff (𝓡∂ (m + 1 + 1)) 𝓘(ℝ) ∞ f) {x : P.M × P.M} (hx : x.1 ≠ x.2)
    (v : Fin (m + 1) → EuclideanSpace ℝ (Fin (m + 1 + 1)) × EuclideanSpace ℝ (Fin (m + 1 + 1))) :
    Manifold.extDeriv ((𝓡∂ (m + 1 + 1)).prod (𝓡∂ (m + 1 + 1))) (fun x => f x.1 • θ x) x v =
      f x.1 * Manifold.extDeriv ((𝓡∂ (m + 1 + 1)).prod (𝓡∂ (m + 1 + 1))) θ x v +
        ∑ i, (-1) ^ i.1 * (Manifold.differential (𝓡∂ (m + 1 + 1)) f x.1 (fun _ => (v i).1) *
          θ x (i.removeNth v)) := by
  have hfx : MDifferentiableAt (𝓡∂ (m + 1 + 1)) 𝓘(ℝ) f x.1 := hf.mdifferentiableAt (by simp)
  have hfst := hfx.hasMFDerivAt.comp x
    (hasMFDerivAt_fst (I := 𝓡∂ (m + 1 + 1)) (I' := 𝓡∂ (m + 1 + 1)) x)
  refine (Manifold.extDeriv_bilinear_comp_apply (ContinuousLinearMap.mul ℝ ℝ)
    hfst.mdifferentiableAt
    ((hθ.contDiffWithinAt x hx).differentiableWithinAt (by simp)) v).trans ?_
  rw [add_comm]
  refine congrArg₂ (· + ·) rfl (Finset.sum_congr rfl fun i _ => ?_)
  rw [hfst.mfderiv, zsmul_eq_mul, Int.cast_pow, Int.cast_neg, Int.cast_one]
  exact congrArg (fun c : ℝ => (-1) ^ i.1 * (c * θ x (i.removeNth v)))
    ((Manifold.differential_apply hfx (v i).1).symm.trans
      (congrArg _ (funext fun k => by rw [Subsingleton.elim k 0]; rfl)))

/-- **The limit of a localised change at an edge.** -/
theorem isClusterEdgeLimit_extDeriv_smul (hθ : IsSmoothOnTwoPoints P θ)
    (hf : ContMDiff (𝓡∂ (m + 1 + 1)) 𝓘(ℝ) ∞ f) {p : P.M}
    (hp : (𝓡∂ (m + 1 + 1)).IsInteriorPoint p)
    {μ : EuclideanSpace ℝ (Fin (m + 1 + 1)) → (EuclideanSpace ℝ (Fin (m + 1 + 1)) ×
      EuclideanSpace ℝ (Fin (m + 1 + 1))) [⋀^Fin m]→L[ℝ] ℝ} (hμ : IsClusterEdgeLimit θ p μ)
    {β : EuclideanSpace ℝ (Fin (m + 1 + 1)) → (EuclideanSpace ℝ (Fin (m + 1 + 1)) ×
      EuclideanSpace ℝ (Fin (m + 1 + 1))) [⋀^Fin (m + 1)]→L[ℝ] ℝ}
    (hβ : IsClusterEdgeLimit
      (Manifold.extDeriv ((𝓡∂ (m + 1 + 1)).prod (𝓡∂ (m + 1 + 1))) θ) p β) :
    IsClusterEdgeLimit
      (Manifold.extDeriv ((𝓡∂ (m + 1 + 1)).prod (𝓡∂ (m + 1 + 1))) fun x => f x.1 • θ x) p
      (f p • β + baseTimesEdge (Manifold.differential (𝓡∂ (m + 1 + 1)) f p) μ) := by
  intro j ε u a b hab
  have h1 := (tendstoWithDeriv_interiorPoints hp ε u a).tendsto_pullback
    (((Manifold.isSmoothForm_differential hf p).continuousOn _
      (mem_extChartAt_target p)).mono_of_mem_nhdsWithin (extChartAt_target_mem_nhdsWithin p))
  have h2 := (hf.continuous.tendsto p).comp (tendsto_interiorPoints hp ε u a)
  have h := (h2.smul (hβ j ε u a b hab)).add
    (((continuous_wedgeForm_pair m).tendsto _).comp (h1.prodMk_nhds (hμ j ε u a b hab)))
  refine (h.congr' ?_).trans_eq ?_
  · filter_upwards [eventually_interiorPoints_ne hp hab] with t ht
    refine ContinuousAlternatingMap.ext fun v => ?_
    refine Eq.trans ?_ (extDeriv_fst_smul hθ hf (x := (interiorPoints p ε t (0, u) a,
      interiorPoints p ε t (0, u) b)) ht _).symm
    refine congrArg₂ (fun c d : ℝ => c + d) rfl ?_
    refine (wedgeForm_apply _ v).trans ((wedgeValue_cons_one _ _ v).trans
      (Finset.sum_congr rfl fun i _ => ?_))
    rw [wedgeValue_singleton_apply]
    rfl
  · refine congrArg 𝓝 (ContinuousAlternatingMap.ext fun v => ?_)
    exact congrArg (fun c : ℝ => f p * edgeTerm β ε u (a, b) v + c)
      (DFunLike.congr_fun (edgeTerm_baseTimesEdge _ μ ε u (a, b)).symm v)

end StatementNotions.BVBFV
