/-
Topological coordinates of the strata of a cylinder.
-/
import Canon.Lemmas.DefectTQFT.SmoothSphere.InnerCoordinates
import Canon.Lemmas.DefectTQFT.SmoothSphere.TopCoordinates
import Canon.Lemmas.OrientedStratified.Cylinder

/-!
# Topological coordinates of the strata of a cylinder

Topological coordinates of a stratum, followed by the height, are topological coordinates of the
product of the stratum with the half line or with the interval.

## Main results

* `SignedModel.hasLocalDegree_of_hasFDerivAt`: the local degree of a differentiable map.
* `OrientedStratified.Stratification.HasTopCoordinates.prodHalf`
* `OrientedStratified.Stratification.HasTopCoordinates.cylinder`
-/

open Set Filter Topology SignedModel
open scoped Manifold

universe u

namespace SignedModel

/-- A map with an invertible derivative has the sign of the determinant as its local degree. -/
theorem hasLocalDegree_of_hasFDerivAt {j : ℕ} {σ : ℤˣ} {g : (Fin j → ℝ) → Fin j → ℝ}
    {g' : (Fin j → ℝ) →L[ℝ] Fin j → ℝ} {x : Fin j → ℝ} (h : HasFDerivAt g g' x)
    (hd : 0 < sign σ * g'.det) (hc : ∀ᶠ y in 𝓝 x, ContinuousAt g y) : HasLocalDegree σ g x := by
  let A := g'.toContinuousLinearEquivOfDetNeZero fun h0 => by simp [h0] at hd
  have h1 : (A.symm : (Fin j → ℝ) →L[ℝ] Fin j → ℝ).comp g' = ContinuousLinearMap.id ℝ _ :=
    ContinuousLinearMap.ext fun v => A.symm_apply_apply v
  exact ⟨A, hd, isOrientationPreservingAt_of_hasFDerivAt_id
    (h1 ▸ (A.symm : (Fin j → ℝ) →L[ℝ] Fin j → ℝ).hasFDerivAt.comp x h)
    (hc.mono fun y hy => A.symm.continuous.continuousAt.comp hy)⟩

end SignedModel

namespace OrientedStratified

namespace Stratification

variable {X : Type u} [TopologicalSpace X] {n j : ℕ} {σ : ℤˣ} {q : X → Fin j → ℝ} {x : X}

/-- Coordinates of a stratum and the height are coordinates of its product with the half line. -/
theorem HasTopCoordinates.prodHalf {M : Stratification fullSpace n X}
    (h : M.HasTopCoordinates j σ q x) (t : (Ici 0 : Set ℝ)) :
    M.prodHalf.HasTopCoordinates (j + 1) σ (fun y => snocEquiv j (q y.1, y.2)) (x, t) := by
  obtain ⟨hx, c, hc, hxc, g, hg, hq⟩ := h
  let ψ := prodStratumHomeomorph M.skeleton (Ici 0) j
  have hd : ψ.toOpenPartialHomeomorph ≫ₕ MaximalAtlas.prodChart (Ici 0) c ∈
      (((M.strataAtlas j).prod (Ici 0) (G' := smoothGroupoid (lastIn j (Ici 0))) fun _ =>
        liftPartial_mem_smoothGroupoid (Ici 0)).comap ψ ψ.isLocalHomeomorph).charts :=
    MaximalAtlas.subset_generate _ _
      ⟨_, MaximalAtlas.prodChart_mem_prod _ _ hc, fun y hy => hy.2, fun _ _ => rfl⟩
  refine ⟨mem_stratumOf_prodSkeleton.2 hx, _, hd, ⟨trivial, ⟨hxc, trivial⟩, trivial⟩, _,
    hg.prod t, ?_⟩
  filter_upwards [(continuous_fst.comp ψ.continuous).continuousAt.eventually hq] with y hy
  let v : (Fin j → ℝ) × ℝ := ((c (ψ y).1).2, y.1.2)
  show snocEquiv j (q y.1.1, y.1.2) =
    snocEquiv j (Prod.map g id ((snocEquiv j).symm (snocEquiv j v)))
  rw [(snocEquiv j).symm_apply_apply]
  exact congrArg (snocEquiv j) (Prod.ext hy rfl)

end Stratification

/-- Coordinates of a stratum and the height are coordinates of its product with the interval, below
the upper end. -/
theorem Stratification.HasTopCoordinates.cylinder {n j : ℕ} {M : Mfd.{u} n} {σ : ℤˣ}
    {q : M.carrier → Fin j → ℝ} {x : M.carrier} (h : M.strat.HasTopCoordinates j σ q x)
    {s : unitInterval} (hs : (s : ℝ) < 1) : (Cylinder.strat M).HasTopCoordinates (j + 1) σ
      (fun y => snocEquiv j (q y.1, y.2)) (x, s) := by
  obtain ⟨t, rfl⟩ : s ∈ range Cylinder.lineToInterval := by rwa [Cylinder.range_lineToInterval]
  refine (hasTopCoordinates_iff_of_isIsoAt (Cylinder.isOrientedIsoAt_incl M false (x, t)).2
    (q := fun y => snocEquiv j (q y.1, Cylinder.lineToInterval y.2))
    (Eventually.of_forall fun _ _ => rfl)).2 ?_
  have h1 := (h.prodHalf t).change (τ := 1) (k := mapLast j fun r => 1 - Real.exp (-r))
    (q' := fun y => snocEquiv j (q y.1, Cylinder.lineToInterval y.2)) ?_
    (Eventually.of_forall fun y _ => ?_)
  · rwa [mul_one] at h1
  · have hd (r : ℝ) : HasDerivAt (fun r => 1 - Real.exp (-r)) (Real.exp (-r)) r := by
      simpa using ((hasDerivAt_neg r).exp.const_sub 1)
    refine hasLocalDegree_of_hasFDerivAt (hasFDerivAt_mapLast (hd _).differentiableAt) ?_ ?_
    · rw [det_prodMap]
      simp [(hd _).deriv, sign_one, ContinuousLinearMap.det, Real.exp_pos]
    · exact Eventually.of_forall fun y =>
        (hasFDerivAt_mapLast (hd _).differentiableAt).continuousAt
  · simp [mapLast, Cylinder.lineToInterval]

end OrientedStratified
