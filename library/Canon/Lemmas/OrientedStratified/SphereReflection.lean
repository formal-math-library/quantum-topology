/-
Orientations of the sphere and reflections.
-/
import Canon.Lemmas.OrientedStratified.LineProduct
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import Mathlib.Analysis.Normed.Module.Connected

/-!
# Orientations of the sphere and reflections

A sphere of positive dimension has two orientations, and a reflection exchanges them.

## Main results

* `OrientedStratified.exists_reflection`
-/

open Set Filter Topology SignedModel MaximalAtlas

noncomputable section

namespace OrientedStratified

/-- Coordinates of positive sign are an isomorphism with Euclidean space. -/
theorem _root_.MaximalAtlas.HasSign.isIsoAt {j : ℕ} {X : Type*} [TopologicalSpace X]
    {a : MaximalAtlas (degreeGroupoid (fullSpace j)) X} {f : X → Euc j} (hf : Continuous f)
    (hi : f.Injective) {x : X} (h : a.HasSign 1 (fun y => (f y).ofLp) x) :
    a.IsIsoAt (eucAtlas j _) f x := by
  obtain ⟨c, hc, hxc, g, hg, hq⟩ := h
  have he : eucChart j ∈ (eucAtlas j (degreeGroupoid (fullSpace j))).charts := by
    unfold eucAtlas singleChartAtlas
    exact MaximalAtlas.subset_generate _ _ rfl
  refine (isIsoAt_iff_hasLocalDegree hc hxc he (mem_univ _) isOpen_univ trivial hf.continuousOn
    hi.injOn).2 ?_
  rw [show (eucChart j (f x)).1 = 1 from rfl, mul_comm]
  refine hg.congr (eventuallyEq_of_chart hxc (by simp [fullSpace]) ?_)
  filter_upwards [hq, eventually_fst_eq hxc] with y hy hy'
  rw [← hy, readIn, ← hy'.2]
  exact congrArg (fun z => (f z).ofLp) (c.left_inv hy'.1).symm

/-- A reflection of a sphere of positive dimension changes the orientation: of two orientations that
it exchanges, one is that of the boundary of the ball. -/
theorem exists_reflection (n : ℕ) : ∃ ρ : UnitSphere (n + 1) ≃ₜ UnitSphere (n + 1),
    ∀ {S S' : Stratification fullSpace (n + 1) (UnitSphere (n + 1))},
      (∀ x, S'.orientation.IsIsoAt S.orientation ρ x) →
        S.IsSphereOriented ∨ S'.IsSphereOriented := by
  let r (p : UnitSphere (n + 1) × (univ : Set ℝ)) : Euc (n + 2) := Real.exp p.2.1 • (p.1 : Euc _)
  have hr : Continuous r := by fun_prop
  have hn (p) : ‖r p‖ = Real.exp p.2.1 := by simp [r, norm_smul]
  have hi : r.Injective := fun p q h => by
    have h1 : p.2 = q.2 := Subtype.ext (Real.exp_injective (by rw [← hn, ← hn, h]))
    refine Prod.ext (Subtype.ext ?_) h1
    simpa [r, h1, (Real.exp_pos _).ne'] using h
  have : PreconnectedSpace (UnitSphere (n + 1)) :=
    isPreconnected_iff_preconnectedSpace.1 (isPreconnected_sphere
      (Module.lt_rank_of_lt_finrank (by simp)) _ _)
  have : PreconnectedSpace (univ : Set ℝ) :=
    isPreconnected_iff_preconnectedSpace.1 isPreconnected_univ
  have key (S : Stratification fullSpace (n + 1) (UnitSphere (n + 1))) :
      ∃ σ, ∀ p, S.prodLine.orientation.HasSign σ (fun q => (r q).ofLp) p :=
    (exists_hasSign_of_isPreconnected isOpen_univ (by fun_prop)
      (fun p _ q _ h => hi (WithLp.ofLp_injective 2 h)) le_rfl isPreconnected_univ).imp
      fun σ h p => h p trivial
  obtain ⟨v, hv⟩ := exists_ne (0 : Euc (n + 2))
  let R := (ℝ ∙ v)ᗮ.reflection
  have hdet : LinearMap.det R.toLinearMap = -1 := by
    rw [Submodule.det_reflection, Submodule.orthogonal_orthogonal, finrank_span_singleton hv,
      pow_one]
  let ρ : UnitSphere (n + 1) ≃ₜ UnitSphere (n + 1) := R.toHomeomorph.subtype fun x => by simp
  let E := EuclideanSpace.equiv (Fin (n + 2)) ℝ
  let A : (Fin (n + 2) → ℝ) ≃L[ℝ] (Fin (n + 2) → ℝ) :=
    E.symm.trans (R.toContinuousLinearEquiv.trans E)
  refine ⟨ρ, fun {S S'} h => ?_⟩
  obtain ⟨σ, hσ⟩ := key S
  rcases Int.units_eq_one_or σ with rfl | rfl
  · exact .inl fun p => (hσ p).isIsoAt hr hi
  · refine .inr fun p => HasSign.isIsoAt hr hi ?_
    have h0 : S'.prodLine.orientation.IsIsoAt S.prodLine.orientation (Prod.map ρ id) p :=
      IsIsoAt.prod (h p.1) p.2 fun _ => liftPartial_mem_degreeGroupoid univ
    have h1 := h0.hasSign_iff.1 (hσ _)
    have h2 : HasLocalDegree (-1) A ((r (ρ p.1, p.2)).ofLp) := by
      refine ⟨A, ?_, (isOrientationPreservingAt_id _).congr (.of_forall fun y => by simp)⟩
      have h3 : (A : (Fin (n + 2) → ℝ) →L[ℝ] Fin (n + 2) → ℝ).det = -1 :=
        (LinearMap.det_conj R.toLinearMap E.toLinearEquiv).trans hdet
      simp [h3, sign]
    have h3 := h1.comp h2
    rw [Int.units_mul_self] at h3
    refine h3.congr (.of_forall fun q => congrArg WithLp.ofLp ?_)
    show r q = R (Real.exp q.2.1 • R (q.1 : Euc (n + 2)))
    rw [map_smul, Submodule.reflection_reflection]

end OrientedStratified
