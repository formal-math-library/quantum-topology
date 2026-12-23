/-
A mutation of diagrams moved to the unit disc.
-/
import Canon.Lemmas.Diagram.PresentsErase
import Canon.Lemmas.Diagram.StraightenCrossing
import Canon.Lemmas.Manifold.BallNormalise
import Canon.Lemmas.StandardForms.OddMutation.PairOfDiagrams
import Mathlib.LinearAlgebra.Determinant

/-!
# The normal form of a mutation of diagrams

Coordinates that reverse the orientation of the plane are composed with the reflection in the
first axis, which commutes with the three turns.  Coordinates that preserve it agree near the
closed disc with a diffeomorphism isotopic to the identity; pulling back by it moves the mutation
to the unit disc and keeps the codes of the diagrams.

* `StandardForms.OddMutation.exists_normalForm`: the mutation in the unit disc, with the codes.
-/

open Set Metric Filter Diagram
open scoped Manifold ContDiff Topology

noncomputable section

namespace StandardForms.OddMutation

variable {n n' : ℕ} {D : PlaneDiagram n} {D' : PlaneDiagram n'}
  {φ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)} {a : Fin 3}

/-- Two of the three maps of the plane commute. -/
theorem planeTurn_comm (a b : Fin 3) (x : EuclideanSpace ℝ (Fin 2)) :
    planeTurn a (planeTurn b x) = planeTurn b (planeTurn a x) := by
  ext k
  fin_cases a <;> fin_cases b <;> fin_cases k <;> simp [planeTurn, vertProj, Knot.halfTurn]

/-- The coordinates may be composed with the reflection in the first axis. -/
theorem isMutationAlong_comp_planeTurn (h : IsMutationAlong D D' φ a) :
    IsMutationAlong D D' (fun x => φ (planeTurn 0 x)) a := by
  set R := planeTurnEquiv 0
  have hR : ∀ x, R x = planeTurn 0 x := planeTurnEquiv_apply 0
  have hd : ∀ x v, fderiv ℝ (fun x => φ (planeTurn 0 x)) x v =
      fderiv ℝ φ (planeTurn 0 x) (planeTurn 0 v) := fun x v => by
    have := ((h.contDiff.differentiable (by simp) (R x)).hasFDerivAt.comp x R.hasFDerivAt).fderiv
    exact congrArg (fun A => A v) this
  have hball : (fun x => φ (planeTurn 0 x)) '' ball 0 1 = φ '' ball 0 1 := by
    ext q
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨_, by simpa [planeTurn_norm] using hx, rfl⟩
    · rintro ⟨x, hx, rfl⟩
      exact ⟨planeTurn 0 x, by simpa [planeTurn_norm] using hx,
        by simp only [planeTurn_involutive (0 : Fin 3) x]⟩
  have hmem : ∀ x ∈ closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1,
      planeTurn 0 x ∈ closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 := fun x hx => by
    simpa [planeTurn_norm] using hx
  refine ⟨h.contDiff.comp R.contDiff, h.injective.comp R.injective, fun x v w hvw => ?_, ?_, ?_,
    fun x hx => ?_, ?_, ?_⟩
  · rw [hd, hd] at hvw
    exact (planeTurn_involutive 0).injective (h.fderiv_injective _ hvw)
  · obtain ⟨δ, hδ, hrad⟩ := h.radial
    refine ⟨δ, hδ, fun x hx => (hrad _ (by rwa [planeTurn_norm])).trans ?_⟩
    rw [planeTurn_norm, discPoints_eq_range]
    simp only [exists_range_iff]
    constructor
    · rintro ⟨k, hk⟩
      refine ⟨Knot.axisPerm 0 k, ?_⟩
      conv_lhs => rw [← planeTurn_involutive 0 x, hk, ← hR, map_smul, hR,
        planeTurn_vertProj_wallPoint]
    · rintro ⟨k, hk⟩
      refine ⟨Knot.axisPerm 0 k, ?_⟩
      conv_lhs => rw [hk]
      rw [← hR, map_smul, hR, planeTurn_vertProj_wallPoint]
  · rw [hball]
    exact h.image_outside
  · show φ (planeTurn 0 (planeTurn a x)) ∈ _ ↔ φ (planeTurn 0 x) ∈ _
    rw [planeTurn_comm]
    exact h.image_inside _ (hmem x hx)
  · rw [hball]
    exact h.branch_outside
  · obtain ⟨ε, hε⟩ := h.branch_inside
    refine ⟨ε, fun x hx i t w hit hw => ?_⟩
    rw [hd] at hw
    obtain ⟨j, s, c, hc, h1, h2, h3⟩ := hε _ (hmem x hx) i t _ hit hw
    rw [planeTurn_comm a 0 x] at h1 h2
    refine ⟨j, s, c, hc, h1, ?_, h3⟩
    rw [h2, hd, planeTurn_comm a 0 w]

/-- A diffeomorphism carries crossings to crossings. -/
theorem mem_crossings_mapDiffeo_iff (D : PlaneDiagram n)
    (g : EuclideanSpace ℝ (Fin 2) ≃ₘ⟮𝓘(ℝ, EuclideanSpace ℝ (Fin 2)),
      𝓘(ℝ, EuclideanSpace ℝ (Fin 2))⟯ EuclideanSpace ℝ (Fin 2)) (q : EuclideanSpace ℝ (Fin 2)) :
    g q ∈ (D.mapDiffeo g).crossings ↔ q ∈ D.crossings := by
  refine exists_congr fun i => exists_congr fun j => exists_congr fun s => exists_congr fun t => ?_
  show g (D i s) = g q ∧ g (D j t) = g q ∧ _ ↔ _
  exact ⟨fun ⟨e, e', hne⟩ => ⟨g.injective e, g.injective e', hne⟩,
    fun ⟨e, e', hne⟩ => ⟨congrArg g e, congrArg g e', hne⟩⟩

/-- A mutation pulled back by a diffeomorphism which agrees with the coordinates near the closed
disc is a mutation in the unit disc. -/
theorem isMutationAlong_mapDiffeo (h : IsMutationAlong D D' φ a)
    (g : EuclideanSpace ℝ (Fin 2) ≃ₘ⟮𝓘(ℝ, EuclideanSpace ℝ (Fin 2)),
      𝓘(ℝ, EuclideanSpace ℝ (Fin 2))⟯ EuclideanSpace ℝ (Fin 2))
    (hg : ∀ᶠ x in 𝓝ˢ (closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1), g.symm x = φ x) :
    IsMutationAlong (D.mapDiffeo g) (D'.mapDiffeo g) id a := by
  obtain ⟨U, hU, hBU, hUeq⟩ := eventually_nhdsSet_iff_exists.1 hg
  obtain ⟨η, hη, hηU⟩ := (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1
    ).exists_cthickening_subset_open hU hBU
  rw [cthickening_closedBall hη.le zero_le_one] at hηU
  have hinv : ∀ x, g (g.symm x) = x := g.apply_symm_apply
  have hinv' : ∀ x, g.symm (g x) = x := g.symm_apply_apply
  have hB : ∀ x ∈ closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1, g.symm x = φ x := fun x hx =>
    hUeq x (hBU hx)
  have hgφ : ∀ x ∈ closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1, g (φ x) = x := fun x hx => by
    rw [← hB x hx, hinv]
  have hball : ∀ q, g q ∈ ball (0 : EuclideanSpace ℝ (Fin 2)) 1 ↔ q ∈ φ '' ball 0 1 := fun q =>
    ⟨fun hq => ⟨g q, hq, by rw [← hB _ (ball_subset_closedBall hq), hinv']⟩, by
      rintro ⟨x, hx, rfl⟩
      rwa [hgφ x (ball_subset_closedBall hx)]⟩
  have hd : ∀ {m : ℕ} (E : PlaneDiagram m) i t,
      deriv ((E.mapDiffeo g) i) t = fderiv ℝ g (E i t) (deriv (E i) t) := fun E i t =>
    ((g.contDiff.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt t
      ((E.contDiff i).differentiable (by simp) t).hasDerivAt).deriv
  have hchain : ∀ x v, fderiv ℝ g (g.symm x) (fderiv ℝ g.symm x v) = v := fun x v => by
    have h3 : fderiv ℝ (g ∘ g.symm) x = (fderiv ℝ g (g.symm x)).comp (fderiv ℝ g.symm x) :=
      fderiv_comp x (g.contDiff.differentiable (by simp) _)
        (g.symm.contDiff.differentiable (by simp) _)
    rw [show (g ∘ g.symm) = id from funext hinv, fderiv_id] at h3
    exact (congrArg (fun A => A v) h3).symm
  have hφd : ∀ x ∈ closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1,
      fderiv ℝ φ x = fderiv ℝ g.symm x := fun x hx =>
    Filter.EventuallyEq.fderiv_eq <| by
      filter_upwards [hU.mem_nhds (hBU hx)] with y hy
      exact (hUeq y hy).symm
  have himg : ∀ {m : ℕ} (E : PlaneDiagram m) q,
      q ∈ ⋃ i, range ((E.mapDiffeo g) i) ↔ g.symm q ∈ ⋃ i, range (E i) := fun E q => by
    simp only [mem_iUnion, mem_range]
    exact exists_congr fun i => exists_congr fun t =>
      ⟨fun e => by rw [← e]; exact (hinv' _).symm, fun e => by
        show g (E i t) = q
        rw [e, hinv]⟩
  refine ⟨contDiff_id, Function.injective_id, fun x => by
    rw [fderiv_id]; exact Function.injective_id, ?_, fun q hq => ?_, fun x hx => ?_,
    fun i t ht => ?_, ?_⟩
  · obtain ⟨δ, hδ, hrad⟩ := h.radial
    refine ⟨min δ η, lt_min hδ hη, fun x hx => ?_⟩
    rw [id_eq, himg, hUeq x (hηU (mem_closedBall_zero_iff.2 (by
      linarith [(abs_lt.1 (hx.trans_le (min_le_right _ _))).2])))]
    exact hrad x (hx.trans_le (min_le_left _ _))
  · rw [image_id] at hq
    rw [himg, himg]
    exact h.image_outside _ fun hm => hq (by
      have := (hball _).2 hm
      rwa [hinv] at this)
  · rw [id_eq, id_eq, himg, himg, hB x hx,
      hB _ (by simpa [planeTurn_norm] using hx)]
    exact h.image_inside x hx
  · rw [image_id] at ht
    obtain ⟨j, s, c, hc, h1, h2, h3⟩ := h.branch_outside i t fun hm => ht ((hball _).2 hm)
    exact ⟨j, s, c, hc, congrArg g h1, by rw [hd, hd, h1, h2, map_smul], h3⟩
  · obtain ⟨ε, hε⟩ := h.branch_inside
    refine ⟨ε, fun x hx i t w hit hw => ?_⟩
    rw [fderiv_id, ContinuousLinearMap.id_apply, hd] at hw
    have hDx : D i t = φ x := by
      rw [← hB x hx]
      exact (hinv' _).symm.trans (congrArg g.symm hit)
    have hw' : fderiv ℝ φ x w = deriv (D i) t := by
      refine (injective_fderiv_diffeomorph g (D i t)) ?_
      rw [← hw, hDx, hφd x hx, ← hB x hx, hchain]
    obtain ⟨j, s, c, hc, h1, h2, h3⟩ := hε x hx i t w hDx hw'
    have hTx : planeTurn a x ∈ closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 := by
      simpa [planeTurn_norm] using hx
    refine ⟨j, s, c, hc, (congrArg g h1).trans (hgφ _ hTx), ?_, h3.trans (and_congr_left' ?_)⟩
    · rw [hd, h1, h2, map_smul, hφd _ hTx, ← hB _ hTx, hchain, fderiv_id,
        ContinuousLinearMap.id_apply]
    · exact (mem_crossings_mapDiffeo_iff D g _).symm

/-- The reflection in the first axis has determinant `-1`. -/
theorem det_planeTurnEquiv_zero :
    (planeTurnEquiv 0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)).det = -1 := by
  show LinearMap.det _ = _
  rw [← LinearMap.det_toMatrix (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis, Matrix.det_fin_two]
  simp [LinearMap.toMatrix_apply, planeTurnEquiv_apply, planeTurn, vertProj, Knot.halfTurn]

/-- **The normal form.**  A mutation is carried by an isotopy of the plane to one in the unit
disc, and codes of the diagrams are codes of the moved diagrams. -/
theorem exists_normalForm (h : IsMutationAlong D D' φ a) {P P' : PD} {o : P.Orientation}
    {o' : P'.Orientation} (hP : P.Presents o D) (hP' : P'.Presents o' D') :
    ∃ (D₀ : PlaneDiagram n) (D₀' : PlaneDiagram n'), IsMutationAlong D₀ D₀' id a ∧
      P.Presents o D₀ ∧ P'.Presents o' D₀' := by
  wlog hdet : 0 < (fderiv ℝ φ 0).det generalizing φ
  · refine this (isMutationAlong_comp_planeTurn h) ?_
    have hne : (fderiv ℝ φ 0).det ≠ 0 := fun h0 => by
      have hbot : LinearMap.ker (fderiv ℝ φ 0).toLinearMap = ⊥ :=
        LinearMap.ker_eq_bot.2 (h.fderiv_injective 0)
      exact LinearMap.bot_lt_ker_of_det_eq_zero (f := (fderiv ℝ φ 0).toLinearMap) h0 |>.ne' hbot
    have hlt : (fderiv ℝ φ 0).det < 0 := lt_of_le_of_ne (not_lt.1 hdet) hne
    have hcomp : fderiv ℝ (fun x => φ (planeTurn 0 x)) 0 = (fderiv ℝ φ 0).comp
        (planeTurnEquiv 0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)) := by
      have h1 := ((h.contDiff.differentiable (by simp) (planeTurnEquiv 0 0)).hasFDerivAt.comp
        (0 : EuclideanSpace ℝ (Fin 2)) (planeTurnEquiv 0).hasFDerivAt).fderiv
      rw [map_zero] at h1
      exact h1
    rw [hcomp]
    show 0 < LinearMap.det ((fderiv ℝ φ 0).toLinearMap ∘ₗ _)
    rw [LinearMap.det_comp]
    have := det_planeTurnEquiv_zero
    change LinearMap.det _ = _ at this
    rw [this, mul_neg, mul_one, neg_pos]
    exact hlt
  obtain ⟨Θ, hΘ, hΘφ⟩ := Manifold.exists_supportedFamily_eqOn_ball (W := univ) isOpen_univ
    (subset_univ _) h.contDiff.contDiffOn h.injective.injOn
    (fun x _ => ⟨h.fderiv_injective x, (LinearMap.injective_iff_surjective
      (f := (fderiv ℝ φ x).toLinearMap)).1 (h.fderiv_injective x)⟩) hdet
  obtain ⟨Θ', hΘ', hinv⟩ := hΘ.exists_inverse
  let ψ : ℝ → EuclideanSpace ℝ (Fin 2) ≃ₘ⟮𝓘(ℝ, EuclideanSpace ℝ (Fin 2)),
      𝓘(ℝ, EuclideanSpace ℝ (Fin 2))⟯ EuclideanSpace ℝ (Fin 2) := fun t =>
    { toFun := Θ' t
      invFun := Θ t
      left_inv := fun x => (hinv t x).2
      right_inv := fun x => (hinv t x).1
      contMDiff_toFun := (hΘ'.contDiff t).contMDiff
      contMDiff_invFun := (hΘ.contDiff t).contMDiff }
  have hiso : ∀ {m : ℕ} (E : PlaneDiagram m), E.NumberedIsotopic (E.mapDiffeo (ψ 1)) := fun E =>
    ⟨fun _ => id, fun _ => isCircleReparam_id, ⟨inferInstance, inferInstance, ψ,
      contMDiff_line_prod_of_contDiff hΘ'.1, Diffeomorph.ext fun x => hΘ'.2.1 x,
      funext fun _ => rfl⟩, fun _ _ => Iff.rfl⟩
  exact ⟨_, _, isMutationAlong_mapDiffeo h (ψ 1) hΘφ, hP.of_numberedIsotopic (hiso D),
    hP'.of_numberedIsotopic (hiso D')⟩

end StandardForms.OddMutation
