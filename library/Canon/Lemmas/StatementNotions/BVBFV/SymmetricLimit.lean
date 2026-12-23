/-
Propagators whose limits at interior points are symmetric.
-/
import Canon.Lemmas.StatementNotions.BVBFV.LocalisedLimit
import Canon.Lemmas.StatementNotions.BVBFV.SmoothHiddenFaces

/-!
# Propagators with symmetric limits

The limit of a propagator at an interior point is symmetric if it changes its sign under the
antipodal map, up to a form of the base point.  The propagators between two that are symmetric up to
smooth forms have such limits, though they need not be symmetric themselves.

## Main results

* `StatementNotions.BVBFV.exists_symmetricEdgeLimit_localised`
-/

open Set Filter Function MeasureTheory
open scoped Manifold ContDiff Topology
open BVBFV QuantisationTheory.BVBFV QuantisationTheory.BVBFV.Union

set_option maxSynthPendingDepth 3

noncomputable section

namespace StatementNotions.BVBFV

section Edges

variable {n m : ℕ} {α α' : EuclideanSpace ℝ (Fin (n + 1)) →
    (EuclideanSpace ℝ (Fin (n + 1)) × EuclideanSpace ℝ (Fin (n + 1))) [⋀^Fin m]→L[ℝ] ℝ}
  {δ δ' : EuclideanSpace ℝ (Fin (n + 1)) [⋀^Fin m]→L[ℝ] ℝ}

/-- Sums of symmetric edge forms are symmetric. -/
theorem isSymmetricEdgeForm_add (h : IsSymmetricEdgeForm α δ) (h' : IsSymmetricEdgeForm α' δ') :
    IsSymmetricEdgeForm (α + α') (δ + δ') where
  radial w hw v i s hv := by
    show α w v + α' w v = 0
    rw [h.radial w hw v i s hv, h'.radial w hw v i s hv, add_zero]
  homogeneous w hw s hs :=
    Eq.trans rfl (congrArg₂ (· + ·) (h.homogeneous w hw s hs) (h'.homogeneous w hw s hs))
  symmetric w hw := by
    refine Eq.trans ?_ (congrArg₂ (· + ·) (h.symmetric w hw) (h'.symmetric w hw))
    exact ContinuousAlternatingMap.ext fun v => add_add_add_comm (α w v) (α' w v) _ _

/-- Multiples of symmetric edge forms are symmetric. -/
theorem isSymmetricEdgeForm_smul (c : ℝ) (h : IsSymmetricEdgeForm α δ) :
    IsSymmetricEdgeForm (c • α) (c • δ) where
  radial w hw v i s hv := by
    show c * α w v = 0
    rw [h.radial w hw v i s hv, mul_zero]
  homogeneous w hw s hs := Eq.trans rfl (congrArg (c • ·) (h.homogeneous w hw s hs))
  symmetric w hw := (smul_add c (α w) _).symm.trans (congrArg (c • ·) (h.symmetric w hw))

/-- The values of a one-form of the base point times the form of an edge. -/
theorem baseTimesEdge_apply (a : EuclideanSpace ℝ (Fin (n + 1)) [⋀^Fin 1]→L[ℝ] ℝ)
    (w : EuclideanSpace ℝ (Fin (n + 1)))
    (v : Fin (m + 1) → EuclideanSpace ℝ (Fin (n + 1)) × EuclideanSpace ℝ (Fin (n + 1))) :
    baseTimesEdge a α w v =
      ∑ i : Fin (m + 1), (-1) ^ i.1 * (a (fun _ => (v i).1) * α w (i.removeNth v)) :=
  (wedgeForm_apply _ v).trans ((wedgeValue_cons_one _ _ v).trans
    (Finset.sum_congr rfl fun i _ => by rw [wedgeValue_singleton_apply]; rfl))

/-- A one-form of the base point times a symmetric edge form is symmetric. -/
theorem isSymmetricEdgeForm_baseTimesEdge (a : EuclideanSpace ℝ (Fin (n + 1)) [⋀^Fin 1]→L[ℝ] ℝ)
    (h : IsSymmetricEdgeForm α δ) :
    IsSymmetricEdgeForm (baseTimesEdge a α) (wedgeForm (m + 1) [⟨1, a⟩, ⟨m, δ⟩]) where
  radial w hw v i s hv := by
    refine (baseTimesEdge_apply a w v).trans (Finset.sum_eq_zero fun k _ => ?_)
    rcases eq_or_ne k i with rfl | hk
    · rw [hv, a.map_coord_zero 0 rfl, zero_mul, mul_zero]
    · obtain ⟨k', hk'⟩ := Fin.exists_succAbove_eq hk.symm
      rw [h.radial w hw (k.removeNth v) k' s (by rw [Fin.removeNth, hk', hv]), mul_zero, mul_zero]
  homogeneous w hw s hs := by
    ext v
    refine (baseTimesEdge_apply a (s • w) _).trans (Eq.trans (Finset.sum_congr rfl fun i _ => ?_)
      (baseTimesEdge_apply a w v).symm)
    exact congrArg (fun c => (-1) ^ i.1 * (a (fun _ => (v i).1) * c))
      (DFunLike.congr_fun (h.homogeneous w hw s hs) (i.removeNth v))
  symmetric w hw := by
    ext v
    refine (congrArg₂ (· + ·) (baseTimesEdge_apply a w v) (baseTimesEdge_apply a (-w) _)).trans ?_
    refine Eq.trans ?_ ((wedgeForm_apply _ _).trans (wedgeValue_cons_one _ _ _)).symm
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [wedgeValue_singleton_apply, ← mul_add]
    refine congrArg _ ((mul_add _ _ _).symm.trans (congrArg _ ?_))
    exact DFunLike.congr_fun (h.symmetric w hw) (i.removeNth v)

end Edges

section Localised

/-- The limit of a multiple. -/
theorem isClusterEdgeLimit_smul {n m : ℕ} {P : PolarisedManifold n} {η : P.PairForm m} {x : P.M}
    {α : EuclideanSpace ℝ (Fin (n + 1)) →
      (EuclideanSpace ℝ (Fin (n + 1)) × EuclideanSpace ℝ (Fin (n + 1))) [⋀^Fin m]→L[ℝ] ℝ}
    (c : ℝ) (h : IsClusterEdgeLimit η x α) : IsClusterEdgeLimit (c • η) x (c • α) :=
  fun j ε u a b hab => ((h j ε u a b hab).const_smul c).congr fun _ =>
    ContinuousAlternatingMap.ext fun _ => rfl

variable {m : ℕ} {P : PolarisedManifold (m + 1)} {η : P.PairForm (m + 1)} {θ Q : P.PairForm m}

/-- **The limit of a localised change**: if `η` and `η + dθ` are symmetric up to smooth forms and
`θ` sums with its transpose to a smooth form, the limits of `η + d (f θ)` are symmetric. -/
theorem exists_symmetricEdgeLimit_localised (hm : Even (m + 1)) (hη : IsSmoothOnTwoPoints P η)
    (hs : IsSymmetricUpToSmooth η) (hθ : IsSmoothOnTwoPoints P θ)
    (hs' : IsSymmetricUpToSmooth (P := P)
      (η + Manifold.extDeriv ((𝓡∂ (m + 1 + 1)).prod (𝓡∂ (m + 1 + 1))) θ))
    (hQ : ∀ y : P.M, (𝓡∂ (m + 1 + 1)).IsInteriorPoint y →
      ContDiffAt ℝ ∞ (Manifold.formInChartB ((𝓡∂ (m + 1 + 1)).prod (𝓡∂ (m + 1 + 1))) (y, y) Q)
        (extChartAt ((𝓡∂ (m + 1 + 1)).prod (𝓡∂ (m + 1 + 1))) (y, y) (y, y)))
    (hQe : ∀ y : P.M × P.M, y.1 ≠ y.2 → ∀ w,
      Q y w = θ y w + θ y.swap fun i => ((w i).2, (w i).1)) {f : P.M → ℝ}
    (hf : ContMDiff (𝓡∂ (m + 1 + 1)) 𝓘(ℝ) ∞ f) {x : P.M}
    (hx : (𝓡∂ (m + 1 + 1)).IsInteriorPoint x) :
    ∃ α δ, IsSymmetricEdgeForm α δ ∧ IsClusterEdgeLimit (P := P) (η +
      Manifold.extDeriv ((𝓡∂ (m + 1 + 1)).prod (𝓡∂ (m + 1 + 1))) fun z => f z.1 • θ z) x α := by
  have hdθ := (isSmoothOnTwoPointsIn_univ_iff.2 hθ).extDeriv isOpen_univ
  obtain ⟨α, δ, hα, hlim⟩ := exists_symmetricEdgeLimit hm hη hs hx
  obtain ⟨α', δ', hα', hlim'⟩ := exists_symmetricEdgeLimit hm (isSmoothOnTwoPointsIn_univ_iff.1
    ((isSmoothOnTwoPointsIn_univ_iff.2 hη).add hdθ)) hs' hx
  obtain ⟨β, δ₁, hβ, hβlim⟩ := exists_symmetricEdgeLimit_of_add_swap hθ hQ hQe hx
  have hd : IsClusterEdgeLimit (P := P)
      (Manifold.extDeriv ((𝓡∂ (m + 1 + 1)).prod (𝓡∂ (m + 1 + 1))) θ) x (α' + (-1 : ℝ) • α) := by
    have h := isClusterEdgeLimit_add hlim' (isClusterEdgeLimit_smul (-1) hlim)
    rwa [neg_one_smul ℝ η, add_neg_cancel_comm] at h
  exact ⟨_, _, isSymmetricEdgeForm_add hα (isSymmetricEdgeForm_add (isSymmetricEdgeForm_smul (f x)
    (isSymmetricEdgeForm_add hα' (isSymmetricEdgeForm_smul (-1) hα)))
      (isSymmetricEdgeForm_baseTimesEdge _ hβ)),
    isClusterEdgeLimit_add hlim (isClusterEdgeLimit_extDeriv_smul hθ hf hx hβlim hd)⟩

end Localised

end StatementNotions.BVBFV
