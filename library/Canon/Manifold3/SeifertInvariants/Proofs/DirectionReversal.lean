/-
A one-sided loop of the base reverses the direction of the fibres.
-/
import Canon.Bridge.Proofs.Manifold.OrientationLoop
import Canon.Lemmas.NormalSurfaces.SeifertClass.DirectionSigns
import Canon.Lemmas.Surface.StandardSmooth
import Mathlib.Analysis.Convex.Contractible

/-!
# One-sided loops reverse the direction of the fibres

A strip of the base glued by a reflection across its centre lifts to the directions.  If the lift
closed up, the round fibres over the strip would be a loop of embedded spaces of the manifold that
reverses the orientation, and the manifold is oriented.

## Main results

* `NormalSurfaces.SeifertClass.IsRoundSection.not_keepsDirection_of_strip`.
-/

open Set Filter Topology Manifold3 FundamentalGroup Metric Surface
open scoped Manifold

noncomputable section

namespace NormalSurfaces.SeifertClass

variable {M : Type*} [TopologicalSpace M] {S : SeifertFibration M} {T : Set (ℂ × Circle → M)}
  {R : Set (Quotient S.fibres)} {s : Quotient S.fibres → M} (hs : IsRoundSection S T R s)
  {x₀ : directions S T R s}
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) 1 M]
  (o : Manifold.Orientation (𝓡 3) M)

namespace IsRoundSection

include hs o

/-- **A reflected strip reverses the direction.** -/
theorem not_keepsDirection_of_strip {g : FundamentalGroup R (directionMap x₀)} {c : C(Circle, R)}
    (hg : RepresentsLoop g c) (G : C(ℝ × ℝ, R)) (hinj : IsLocallyInjective G)
    (hper : ∀ t v, G (t + 1, v) = G (t, -v))
    (hc : ∀ t : ℝ, G (t, 0) = c (Circle.exp (2 * Real.pi * t))) :
    ¬ KeepsDirection hs x₀ g := by
  intro hk
  have covp := hs.isCoveringMap_directionMap
  obtain ⟨y, hy⟩ := hs.exists_pair (G (0, 0)).2
  obtain ⟨L, ⟨-, hL⟩, -⟩ := covp.existsUnique_continuousMap_lifts G (0, 0) y (Subtype.ext hy)
  have hclosed : L (1, 0) = L (0, 0) := by
    exact (hs.keepsDirection_iff_lift hg ⟨fun t => L ((t : ℝ), 0), by fun_prop⟩
      fun t => (congrFun hL _).trans (hc t)).1 hk
  -- the lift is glued as the strip
  have hLper : ∀ t v, L (t + 1, v) = L (t, -v) := fun t v => by
    have h := covp.eq_of_comp_eq (g₁ := fun p : ℝ × ℝ => L (p.1 + 1, -p.2)) (g₂ := L)
      (by fun_prop) L.continuous (funext fun p => by
        show directionMap (L (p.1 + 1, -p.2)) = directionMap (L p)
        rw [show directionMap (L (p.1 + 1, -p.2)) = G (p.1 + 1, -p.2) from congrFun hL _,
          show directionMap (L p) = G p from congrFun hL _, hper, neg_neg])
      (0, 0) (by simpa using hclosed)
    simpa using congrFun h (t, -v)
  -- the fibres over it
  let K : (ℝ × ℝ) × ℝ → M := fun p => dirCoord (L p.1) (Circle.exp p.2)
  have hKc : Continuous K :=
    continuous_subtype_val.comp (hs.isCoveringMap_directionProd.continuous.comp
      ((by fun_prop : Continuous fun p : (ℝ × ℝ) × ℝ => (L p.1, Circle.exp p.2))))
  have hKi : ∀ p, ∃ U, IsOpen U ∧ p ∈ U ∧ InjOn K U := fun p => by
    obtain ⟨A, hA, hpA, hAi⟩ := hinj p.1
    obtain ⟨B, hB, hpB, hBi⟩ := isLocalHomeomorph_circleExp.isLocallyInjective p.2
    obtain ⟨C, hC, hpC, hCi⟩ :=
      hs.isCoveringMap_directionProd.isLocalHomeomorph.isLocallyInjective (L p.1, Circle.exp p.2)
    refine ⟨(A ×ˢ B) ∩ (fun q => (L q.1, Circle.exp q.2)) ⁻¹' C,
      (hA.prod hB).inter (hC.preimage (by fun_prop)), ⟨⟨hpA, hpB⟩, hpC⟩, fun q hq q' hq' h => ?_⟩
    have h1 := hCi hq.2 hq'.2 (Subtype.ext h)
    refine Prod.ext (hAi hq.1.1 hq'.1.1 ?_) (hBi hq.1.2 hq'.1.2 (congrArg Prod.snd h1))
    exact (congrFun hL q.1).symm.trans
      ((congrArg directionMap (congrArg Prod.fst h1)).trans (congrFun hL q'.1))
  choose U hU hpU hUi using hKi
  obtain ⟨δ, hδ, hball⟩ := lebesgue_number_lemma_of_metric
    (s := (fun t : ℝ => (((t, 0), 0) : (ℝ × ℝ) × ℝ)) '' Icc 0 1)
    (isCompact_Icc.image (by fun_prop)) hU fun p _ => mem_iUnion.2 ⟨p, hpU p⟩
  let τ : ℝ → ℝ := fun r => δ / 2 * Real.arctan r
  have hτb : ∀ r, |τ r| < δ := fun r => by
    have h1 := Real.arctan_lt_pi_div_two r
    have h2 := Real.neg_pi_div_two_lt_arctan r
    have h3 := Real.pi_lt_four
    rw [abs_lt]
    constructor <;> simp only [τ] <;> nlinarith
  have hτi : Function.Injective τ :=
    (mul_right_injective₀ (by positivity)).comp Real.arctan_injective
  have hτn : ∀ r, τ (-r) = -τ r := fun r => by simp [τ, Real.arctan_neg]
  have hτc : Continuous τ := continuous_const.mul Real.continuous_arctan
  let F : unitInterval × EuclideanSpace ℝ (Fin 3) → M := fun q =>
    K ((((q.1 : ℝ) + τ (q.2 1)), τ (q.2 0)), τ (q.2 2))
  refine o.false_of_reflected_loop F (hKc.comp (by fun_prop)) (fun t x x' h => ?_)
    ((coordFlip ![true, false, false]).toContinuousLinearEquiv :
      EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3)) ?_ fun x => ?_
  · obtain ⟨i, hi⟩ := hball _ ⟨(t : ℝ), t.2, rfl⟩
    have hmem : ∀ x : EuclideanSpace ℝ (Fin 3),
        (((((t : ℝ) + τ (x 1)), τ (x 0)), τ (x 2)) : (ℝ × ℝ) × ℝ) ∈ U i := fun x => hi (by
      simp only [mem_ball, Prod.dist_eq, Real.dist_eq, max_lt_iff, add_sub_cancel_left, sub_zero]
      exact ⟨⟨hτb _, hτb _⟩, hτb _⟩)
    have h1 := hUi i (hmem x) (hmem x') h
    simp only [Prod.mk.injEq, add_right_inj] at h1
    ext k
    fin_cases k
    · exact hτi h1.1.2
    · exact hτi h1.1.1
    · exact hτi h1.2
  · have h := det_coordFlip ![true, false, false]
    rw [Fin.prod_univ_three] at h
    simp at h
    exact h.trans_lt (by norm_num)
  · show K _ = K _
    have h0 : ∀ k, (((coordFlip ![true, false, false]).toContinuousLinearEquiv :
        EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3)) x) k =
          if ![true, false, false] k then -x k else x k := coordFlip_apply _ x
    simp only [h0, K]
    simp [hτn, hLper, add_comm (1 : ℝ)]

end IsRoundSection

end NormalSurfaces.SeifertClass
