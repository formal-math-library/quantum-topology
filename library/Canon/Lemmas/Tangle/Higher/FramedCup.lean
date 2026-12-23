import Canon.Lemmas.Bordism.Higher.Cup
import Canon.Lemmas.Tangle.Higher.FramedCircle
import Canon.Lemmas.Tangle.Higher.PlaneLine
import Canon.Tangle.Higher.Tang

/-!
# The framed cup

The arc `t = 1/2 + 2 v^2`, `t < 1` of a parabola in the plane, the cup of
`Canon.Lemmas.Bordism.Higher.Cup`, is a framed curve: its normal line at the point `(v, t)` is
spanned by `(4 v, -1)`, so that its Gauss map is not constant, and the vectors
`((1 - τ) 4 v + τ, -(1 - τ))` turn this normal line to the base line.

## Main definitions

* `HigherTangle.planeCup`: the cup as a subset of the Euclidean plane.
* `HigherTangle.planeCupFraming`: its framing.
* `HigherTangle.TangSimplex.cup`: the framed cup as a simplex of the space of framed curves.

## Main statements

* `HigherTangle.TangSimplex.toSubmodule_framing_zero_of_fibre_eq_cup`: every framing of the cup
  starts at the normal lines of the parabola.
* `HigherTangle.Tang.exists_cup_source_target`: the cup is a 1-morphism from the empty tangle to
  a tangle with two arcs.
-/

open scoped ContDiff

namespace HigherTangle

open HigherBord Module

/-- The cup of the Euclidean plane `ℝ^1 × ℝ^1`: the points `(v, t)` with `t = 1/2 + 2 v^2` and
`t < 1`. -/
def planeCup : Set (EuclideanSpace ℝ (Fin 1 ⊕ Fin (0 + 1))) :=
  {v | v (Sum.inr 0) = 1 / 2 + 2 * v (Sum.inl 0) ^ 2 ∧ v (Sum.inr 0) < 1}

/-- The equation `t - 1/2 - 2 v^2 = 0` of the parabola. -/
noncomputable def planeCupEq (v : EuclideanSpace ℝ (Fin 1 ⊕ Fin (0 + 1))) : Fin 1 → ℝ :=
  fun _ => v (Sum.inr 0) - 1 / 2 - 2 * v (Sum.inl 0) ^ 2

/-- The derivative of the equation of the parabola at `(v, t)`: `w ↦ w_t - 4 v w_v`. -/
noncomputable def planeCupDeriv (v : EuclideanSpace ℝ (Fin 1 ⊕ Fin (0 + 1))) :
    EuclideanSpace ℝ (Fin 1 ⊕ Fin (0 + 1)) →L[ℝ] Fin 1 → ℝ :=
  ContinuousLinearMap.pi fun _ =>
    EuclideanSpace.proj (Sum.inr 0 : Fin 1 ⊕ Fin (0 + 1)) -
      (4 * v (Sum.inl 0)) • EuclideanSpace.proj (Sum.inl 0 : Fin 1 ⊕ Fin (0 + 1))

/-- The derivative of the equation of the parabola at `v` is `planeCupDeriv v`. -/
theorem fderiv_planeCupEq (v : EuclideanSpace ℝ (Fin 1 ⊕ Fin (0 + 1))) :
    fderiv ℝ planeCupEq v = planeCupDeriv v := by
  refine HasFDerivAt.fderiv ?_
  rw [hasFDerivAt_pi']
  intro i
  have h0 : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin 1 ⊕ Fin (0 + 1)) => (x (Sum.inl 0) : ℝ))
      (EuclideanSpace.proj (Sum.inl 0 : Fin 1 ⊕ Fin (0 + 1)) :
        EuclideanSpace ℝ (Fin 1 ⊕ Fin (0 + 1)) →L[ℝ] ℝ) v :=
    (EuclideanSpace.proj (Sum.inl 0 : Fin 1 ⊕ Fin (0 + 1)) :
      EuclideanSpace ℝ (Fin 1 ⊕ Fin (0 + 1)) →L[ℝ] ℝ).hasFDerivAt
  have h1 : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin 1 ⊕ Fin (0 + 1)) => (x (Sum.inr 0) : ℝ))
      (EuclideanSpace.proj (Sum.inr 0 : Fin 1 ⊕ Fin (0 + 1)) :
        EuclideanSpace ℝ (Fin 1 ⊕ Fin (0 + 1)) →L[ℝ] ℝ) v :=
    (EuclideanSpace.proj (Sum.inr 0 : Fin 1 ⊕ Fin (0 + 1)) :
      EuclideanSpace ℝ (Fin 1 ⊕ Fin (0 + 1)) →L[ℝ] ℝ).hasFDerivAt
  have := (h1.sub_const (1 / 2)).sub ((h0.pow 2).const_mul 2)
  refine this.congr_fderiv ?_
  ext w
  simp [planeCupDeriv]
  ring

/-- The derivative of the equation of the parabola, in coordinates. -/
theorem planeCupDeriv_apply (v w : EuclideanSpace ℝ (Fin 1 ⊕ Fin (0 + 1))) :
    planeCupDeriv v w = fun _ => w (Sum.inr 0) - 4 * v (Sum.inl 0) * w (Sum.inl 0) := by
  ext i
  simp [planeCupDeriv]

/-- The cup is cut out by the equation of the parabola, at each of its points. -/
theorem isLocalEquation_planeCup {v : EuclideanSpace ℝ (Fin 1 ⊕ Fin (0 + 1))}
    (hv : v ∈ planeCup) : IsLocalEquation planeCup v planeCupEq := by
  refine ⟨?_, fun y => ⟨EuclideanSpace.single (Sum.inr 0) (y 0), ?_⟩,
    {w | w (Sum.inr 0) < 1}, ?_, hv.2, ?_⟩
  · rw [contDiff_pi]
    intro i
    exact (((EuclideanSpace.proj (Sum.inr 0 : Fin 1 ⊕ Fin (0 + 1)) :
      EuclideanSpace ℝ (Fin 1 ⊕ Fin (0 + 1)) →L[ℝ] ℝ).contDiff.sub contDiff_const).sub
        (contDiff_const.mul ((EuclideanSpace.proj (Sum.inl 0 : Fin 1 ⊕ Fin (0 + 1)) :
          EuclideanSpace ℝ (Fin 1 ⊕ Fin (0 + 1)) →L[ℝ] ℝ).contDiff.pow 2)))
  · rw [fderiv_planeCupEq, planeCupDeriv_apply]
    ext i
    rw [Subsingleton.elim i 0]
    simp
  · exact isOpen_lt ((EuclideanSpace.proj (Sum.inr 0 : Fin 1 ⊕ Fin (0 + 1)) :
      EuclideanSpace ℝ (Fin 1 ⊕ Fin (0 + 1)) →L[ℝ] ℝ).continuous) continuous_const
  · ext w
    simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_singleton_iff, planeCup,
      Set.mem_ofPred_eq]
    constructor
    · rintro ⟨⟨h1, -⟩, h2⟩
      refine ⟨?_, h2⟩
      ext i
      simp [planeCupEq, h1]
    · rintro ⟨h, h2⟩
      have h1 := congrFun h 0
      simp only [planeCupEq, Pi.zero_apply] at h1
      exact ⟨⟨by linarith, h2⟩, h2⟩

/-- The vector `(4 v, -1)`, normal to the parabola at the point `(v, t)`. -/
noncomputable def planeCupNormal (v : EuclideanSpace ℝ (Fin 1 ⊕ Fin (0 + 1))) :
    EuclideanSpace ℝ (Fin 1 ⊕ Fin (0 + 1)) :=
  (4 * v (Sum.inl 0)) • EuclideanSpace.single (Sum.inl 0) 1 - EuclideanSpace.single (Sum.inr 0) 1

/-- The inner product with `(4 v, -1)` is the functional `w ↦ 4 v w_v - w_t`. -/
theorem inner_planeCupNormal (v w : EuclideanSpace ℝ (Fin 1 ⊕ Fin (0 + 1))) :
    inner ℝ (planeCupNormal v) w = 4 * v (Sum.inl 0) * w (Sum.inl 0) - w (Sum.inr 0) := by
  simp [planeCupNormal, inner_sub_left, inner_smul_left, EuclideanSpace.inner_single_left]

/-- The tangent space of the cup at a point is the line orthogonal to the normal vector. -/
theorem tangentSpace_planeCup {v : EuclideanSpace ℝ (Fin 1 ⊕ Fin (0 + 1))} (hv : v ∈ planeCup) :
    tangentSpace planeCup v = (ℝ ∙ planeCupNormal v)ᗮ := by
  rw [tangentSpace_eq_ker (isLocalEquation_planeCup hv) hv]
  ext w
  rw [LinearMap.mem_ker, Submodule.mem_orthogonal_singleton_iff_inner_right, inner_planeCupNormal]
  change fderiv ℝ planeCupEq v w = 0 ↔ _
  rw [fderiv_planeCupEq, planeCupDeriv_apply]
  constructor
  · intro h
    have h1 := congrFun h 0
    simp only [Pi.zero_apply] at h1
    linarith
  · intro h
    ext i
    simp only [Pi.zero_apply]
    linarith

/-- The vector `((1 - τ) 4 v + τ, -(1 - τ))`: it turns the normal vector of the parabola at
`(v, t)` into the first coordinate vector. -/
noncomputable def planeCupTurn (v : EuclideanSpace ℝ (Fin 1 ⊕ Fin (0 + 1))) (τ : ℝ) :
    EuclideanSpace ℝ (Fin 1 ⊕ Fin (0 + 1)) :=
  ((1 - τ) * (4 * v (Sum.inl 0)) + τ) • EuclideanSpace.single (Sum.inl 0) 1 -
    (1 - τ) • EuclideanSpace.single (Sum.inr 0) 1

/-- At time `0` the turning vector is the normal vector. -/
theorem planeCupTurn_zero (v : EuclideanSpace ℝ (Fin 1 ⊕ Fin (0 + 1))) :
    planeCupTurn v 0 = planeCupNormal v := by
  simp [planeCupTurn, planeCupNormal]

/-- At time `1` the turning vector is the first coordinate vector. -/
theorem planeCupTurn_one (v : EuclideanSpace ℝ (Fin 1 ⊕ Fin (0 + 1))) :
    planeCupTurn v 1 = EuclideanSpace.single (Sum.inl 0) 1 := by
  simp [planeCupTurn]

/-- The turning vector never vanishes. -/
theorem planeCupTurn_ne_zero (v : EuclideanSpace ℝ (Fin 1 ⊕ Fin (0 + 1))) (τ : ℝ) :
    planeCupTurn v τ ≠ 0 := by
  intro h
  have h0 := congrArg (fun u : EuclideanSpace ℝ (Fin 1 ⊕ Fin (0 + 1)) => u (Sum.inl 0)) h
  have h1 := congrArg (fun u : EuclideanSpace ℝ (Fin 1 ⊕ Fin (0 + 1)) => u (Sum.inr 0)) h
  simp [planeCupTurn] at h0 h1
  have h2 : τ = 1 := by linarith
  subst h2
  norm_num at h0

/-- The turning vector is continuous in the point and the time together. -/
theorem continuous_planeCupTurn :
    Continuous fun p : EuclideanSpace ℝ (Fin 1 ⊕ Fin (0 + 1)) × ℝ => planeCupTurn p.1 p.2 := by
  have hv : Continuous fun p : EuclideanSpace ℝ (Fin 1 ⊕ Fin (0 + 1)) × ℝ =>
      (p.1 (Sum.inl 0) : ℝ) :=
    (EuclideanSpace.proj (Sum.inl 0 : Fin 1 ⊕ Fin (0 + 1)) :
      EuclideanSpace ℝ (Fin 1 ⊕ Fin (0 + 1)) →L[ℝ] ℝ).continuous.comp continuous_fst
  exact ((((continuous_const.sub continuous_snd).mul (continuous_const.mul hv)).add
    continuous_snd).smul continuous_const).sub
      ((continuous_const.sub continuous_snd).smul continuous_const)

/-- The framing of the cup with base line the first coordinate axis: the line at the point `v`
and the time `τ` is the line through the vector `planeCupTurn v τ`, which turns the normal vector
of the parabola at `v` into the first coordinate vector. -/
noncomputable def planeCupFraming :
    Framing (StableFraming.self _) (1 + 0) planeCup (basePlane 1 0 1) :=
  Framing.ofEuclidean
    (isSubmanifold := fun v hv => ⟨planeCupEq, isLocalEquation_planeCup hv⟩)
    (toFun := fun v t => ⟨spanProj (planeCupTurn (v : _) (t : ℝ)), by
      rw [spanProj_eq]
      exact isStarProjection_starProjection, by
      rw [spanProj_eq, Submodule.range_starProjection]
      exact finrank_span_singleton (planeCupTurn_ne_zero _ _)⟩)
    (continuous_toFun := Continuous.subtype_mk
      (continuous_spanProj (continuous_planeCupTurn.comp
        ((continuous_subtype_val.comp continuous_fst).prodMk
          (continuous_subtype_val.comp continuous_snd)))
        fun p => planeCupTurn_ne_zero _ _) _)
    (map_zero := fun v => by
      change (spanProj _).range = _
      rw [spanProj_eq, Submodule.range_starProjection, tangentSpace_planeCup v.2,
        Submodule.orthogonal_orthogonal]
      simp [planeCupTurn_zero])
    (map_one := fun v => by
      change (spanProj _).range = _
      rw [spanProj_eq, Submodule.range_starProjection, ← span_single_eq_basePlane]
      simp [planeCupTurn_one])

end HigherTangle

namespace HigherTangle

open HigherBord Module

/-- The cup of the space of embedded bordisms as a family of curves in `ℝ^1 × ℝ^(0+1)`. -/
noncomputable def cupBord : PBordSimplex 1 1 (0 + 1) (fun _ => 1) 0 := PBordSimplex.cup

/-- The framing of the fibres of the cup. -/
noncomputable def cupBordFraming (s : ExtSimplex 0) :
    Framing (StableFraming.self _) (1 + 0) (fibre cupBord.M s) (basePlane 1 0 1) :=
  planeCupFraming

/-- The framings of the fibres of the cup are jointly continuous. -/
theorem continuous_cupBordFraming : Continuous fun p :
      {q : EuclideanSpace ℝ (Fin 1 ⊕ Fin (0 + 1)) × ExtSimplex 0 // q.1 ∈ fibre cupBord.M q.2} ×
        unitInterval => (cupBordFraming p.1.1.2).toFun ⟨p.1.1.1, p.1.2⟩ p.2 := by
  have h1 : Continuous fun p : {q : EuclideanSpace ℝ (Fin 1 ⊕ Fin (0 + 1)) × ExtSimplex 0 //
      q.1 ∈ fibre cupBord.M q.2} × unitInterval => ((⟨p.1.1.1, p.1.2⟩ : planeCup), p.2) :=
    ((continuous_fst.comp (continuous_subtype_val.comp continuous_fst)).subtype_mk _).prodMk
      continuous_snd
  exact (planeCupFraming.continuous_toFun.comp h1).congr fun p => rfl

/-- The framed cup: the cup of the space of embedded bordisms, a bordism from the empty set to
two points with the intervals `[0, 1/4] ≤ [3/4, 1]`, with the framing that turns its normal
lines to the base line. -/
noncomputable def TangSimplex.cup : TangSimplex 1 0 1 (fun _ => 1) 0 where
  toPBordSimplex := cupBord
  framing := cupBordFraming
  continuous_framing := continuous_cupBordFraming

/-- The plane of the framing of the framed cup at a point and a time is the line through the
turning vector. -/
theorem TangSimplex.toSubmodule_cup_framing (s : ExtSimplex 0) (x : fibre TangSimplex.cup.M s)
    (t : unitInterval) :
    ((TangSimplex.cup.framing s).toFun x t).toSubmodule =
      ℝ ∙ planeCupTurn (x : EuclideanSpace ℝ (Fin 1 ⊕ Fin (0 + 1))) (t : ℝ) := by
  change (spanProj _).range = _
  rw [spanProj_eq, Submodule.range_starProjection]

/-- The framing of a simplex of framed curves with a fibre on the cup starts, at every point of
this fibre, at the normal line of the parabola. -/
theorem TangSimplex.toSubmodule_framing_zero_of_fibre_eq_cup {l : ℕ} {k : Fin (0 + 1) → ℕ}
    (σ : TangSimplex 1 0 1 k l) (s : ExtSimplex l) (hσ : fibre σ.M s = planeCup)
    (x : fibre σ.M s) :
    ((σ.framing s).toFun x 0).toSubmodule =
      ℝ ∙ planeCupNormal (x : EuclideanSpace ℝ (Fin 1 ⊕ Fin (0 + 1))) := by
  rw [(σ.framing s).map_zero_eq x]
  have hx : (x : EuclideanSpace ℝ (Fin 1 ⊕ Fin (0 + 1))) ∈ planeCup := hσ ▸ x.2
  rw [congrArg (fun M => tangentSpace M (x : EuclideanSpace ℝ (Fin 1 ⊕ Fin (0 + 1)))) hσ,
    tangentSpace_planeCup hx, Submodule.orthogonal_orthogonal]

/-- The normal lines of the parabola at points with different first coordinates are
different. -/
theorem span_planeCupNormal_injective {v w : EuclideanSpace ℝ (Fin 1 ⊕ Fin (0 + 1))}
    (h : (ℝ ∙ planeCupNormal v) = ℝ ∙ planeCupNormal w) : v (Sum.inl 0) = w (Sum.inl 0) := by
  have hm : planeCupNormal v ∈ ℝ ∙ planeCupNormal w := h ▸ Submodule.mem_span_singleton_self _
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.1 hm
  have h0 := congrArg (fun u : EuclideanSpace ℝ (Fin 1 ⊕ Fin (0 + 1)) => u (Sum.inl 0)) hc
  have h1 := congrArg (fun u : EuclideanSpace ℝ (Fin 1 ⊕ Fin (0 + 1)) => u (Sum.inr 0)) hc
  simp [planeCupNormal] at h0 h1
  subst h1
  linarith

/-- The normal line of the parabola is never the base line. -/
theorem span_planeCupNormal_ne_basePlane (v : EuclideanSpace ℝ (Fin 1 ⊕ Fin (0 + 1))) :
    (ℝ ∙ planeCupNormal v) ≠ basePlane 1 0 1 := by
  intro h
  have hm : planeCupNormal v ∈ basePlane 1 0 1 := h ▸ Submodule.mem_span_singleton_self _
  have h0 := hm 0
  have h1 : (Sum.inr (Fin.natAdd 0 (0 : Fin 1)) : Fin 1 ⊕ Fin (0 + 1)) = Sum.inr 0 :=
    congrArg Sum.inr (Fin.ext (by simp))
  rw [h1] at h0
  simp [planeCupNormal] at h0

section Faces

open CategoryTheory Opposite Simplicial

/-- The cup as a 1-morphism of the space of framed curves in `ℝ^1 × ℝ^1`, with its source and its
target: the cup is the manifold of a vertex of the level `(1)`; its face along the inclusion of
the vertex `0`, its part over the interval `[0, 1/4]`, is empty, and its face along the inclusion
of the vertex `1`, its part over the interval `[3/4, 1]`, consists of the two arcs of the
parabola with `3/4 < t < 1`. -/
theorem Tang.exists_cup_source_target :
    ∃ σ : ((Tang 1 0 1).obj (op fun _ => ⦋1⦌)) _⦋0⦌,
      (∀ s, fibre σ.M s = planeCup) ∧
      (((Tang 1 0 1).map (Quiver.Hom.op (X := fun _ => ⦋0⦌) (Y := fun _ => ⦋1⦌)
          fun _ => SimplexCategory.δ 1)).app _ σ).M = ∅ ∧
      ∀ s, fibre (((Tang 1 0 1).map (Quiver.Hom.op (X := fun _ => ⦋0⦌) (Y := fun _ => ⦋1⦌)
          fun _ => SimplexCategory.δ 0)).app _ σ).M s =
        {v | v (Sum.inr 0) = 1 / 2 + 2 * v (Sum.inl 0) ^ 2 ∧ 3 / 4 < v (Sum.inr 0) ∧
          v (Sum.inr 0) < 1} := by
  refine ⟨TangSimplex.cup, fun s => rfl, ?_, fun s => Set.ext fun v => ?_⟩
  · refine Set.eq_empty_iff_forall_notMem.2 fun x hx => ?_
    have h1 : x ∈ cupSet := hx.1
    have h2 : x.2.1 0 < 1 / 4 := (hx.2 0).2
    have h3 := h1.1
    nlinarith [sq_nonneg (x.1 0)]
  · change (v ∈ planeCup ∧ ∀ i : Fin (0 + 1),
      cupIntervals.a ((SimplexCategory.δ (0 : Fin 2)).toOrderHom 0) s < v (Sum.inr i) ∧
        v (Sum.inr i) < cupIntervals.b ((SimplexCategory.δ (0 : Fin 2)).toOrderHom 0) s) ↔ _
    have hδ : (SimplexCategory.δ (0 : Fin 2)).toOrderHom (0 : Fin 1) = 1 := rfl
    rw [hδ]
    constructor
    · rintro ⟨⟨h1, h2⟩, h3⟩
      have h4 := (h3 0).1
      norm_num at h4
      exact ⟨h1, h4, h2⟩
    · rintro ⟨h1, h2, h3⟩
      refine ⟨⟨h1, h3⟩, fun i => ?_⟩
      obtain rfl : i = 0 := Fin.ext (by simp)
      norm_num
      exact ⟨h2, h3⟩

end Faces

end HigherTangle
