/-
The geodesics, parallel fields and geodesic field of the proofs are the published ones.
-/
import Canon.Lemmas.Riemannian.Geodesic.Exponential
import Canon.Published3.Riemannian.Geodesic

/-!
# Geodesics in coordinates

* `Published3.Riemannian.isGeodesicOn_iff`: the geodesics of `Riemannian.IsGeodesicOn` are those of
  `Published3.Riemannian.IsGeodesicOn` that stay in the domain of the metric.
* `Published3.Riemannian.isParallelAlong_iff`: a family of linear maps is parallel for
  `Riemannian.IsParallelAlong` when it moves every vector by parallel transport.
* `Published3.Riemannian.geodesicField_eq`: the two geodesic fields are equal.
* `Published3.Riemannian.isGeodesicOn_const_univ`: the geodesics of a constant metric are the
  straight lines, run at constant speed.
-/

open Set

namespace Published3.Riemannian

section Flat

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- For a constant metric the parallel fields are those with derivative zero. -/
theorem isParallelAlong_const (B : F →L[ℝ] F →L[ℝ] ℝ) (c V : ℝ → F) (s : Set ℝ) :
    IsParallelAlong (fun _ => B) c V s ↔
      ∀ t ∈ s, DifferentiableAt ℝ c t ∧ HasDerivAt V 0 t := by
  simp [IsParallelAlong, _root_.Riemannian.christoffel, _root_.Riemannian.christoffelLower]

/-- For a constant metric the geodesics over the whole line are the straight lines, run at constant
speed. -/
theorem isGeodesicOn_const_univ (B : F →L[ℝ] F →L[ℝ] ℝ) (c : ℝ → F) :
    IsGeodesicOn (fun _ => B) c univ ↔ ∃ a v : F, ∀ t, c t = a + t • v := by
  constructor
  · intro h
    have h1 := (isParallelAlong_const B c (deriv c) univ).1 h.isParallelAlong_deriv
    have h2 : ∀ t, deriv c t = deriv c 0 := fun t =>
      is_const_of_deriv_eq_zero (fun r => (h1 r trivial).2.differentiableAt)
        (fun r => (h1 r trivial).2.deriv) t 0
    have h3 : ∀ t, HasDerivAt (fun r => c r - r • deriv c 0) 0 t := fun t => by
      have := (h1 t trivial).1.hasDerivAt.fun_sub ((hasDerivAt_id' t).smul_const (deriv c 0))
      rw [h2 t] at this
      simpa using this
    refine ⟨c 0, deriv c 0, fun t => ?_⟩
    have h4 := is_const_of_deriv_eq_zero (fun r => (h3 r).differentiableAt) (fun r => (h3 r).deriv)
      t 0
    simp only [zero_smul, sub_zero] at h4
    rw [← h4]
    abel
  · rintro ⟨a, v, h⟩
    have h1 : ∀ t, HasDerivAt c v t := fun t => by
      have := ((hasDerivAt_id t).smul_const v).const_add a
      rw [one_smul] at this
      exact this.congr_of_eventuallyEq (Filter.Eventually.of_forall h)
    have h2 : deriv c = fun _ => v := funext fun t => (h1 t).deriv
    refine ⟨isOpen_univ, (isParallelAlong_const B c (deriv c) univ).2 fun t _ =>
      ⟨(h1 t).differentiableAt, ?_⟩⟩
    rw [h2]
    exact hasDerivAt_const t v

end Flat

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {g : E → E →L[ℝ] E →L[ℝ] ℝ} {U : Set E} {c : ℝ → E} {s : Set ℝ}

omit [FiniteDimensional ℝ E] in
/-- The geodesics of the proofs are the geodesics that stay in the domain of the metric. -/
theorem isGeodesicOn_iff :
    _root_.Riemannian.IsGeodesicOn g U c s ↔ MapsTo c s U ∧ IsGeodesicOn g c s :=
  ⟨fun h => ⟨h.mem, h.isOpen, fun t ht =>
    ⟨(h.hasDerivAt t ht).differentiableAt, h.hasDerivAt_deriv t ht⟩⟩, fun h =>
    ⟨h.2.isOpen, h.1, fun t ht => (h.2.isParallelAlong_deriv t ht).1.hasDerivAt,
      fun t ht => (h.2.isParallelAlong_deriv t ht).2⟩⟩

/-- A family of linear maps whose values on all vectors are differentiable is differentiable. -/
theorem hasDerivAt_clm_of_apply {P : ℝ → E →L[ℝ] E} {L : E →L[ℝ] E} {t : ℝ}
    (h : ∀ a, HasDerivAt (fun r => P r a) (L a) t) : HasDerivAt P L t := by
  let b := Module.finBasis ℝ E
  have hs : ∀ A : E →L[ℝ] E,
      A = ∑ i, (LinearMap.toContinuousLinearMap (b.coord i)).smulRight (A (b i)) := fun A => by
    refine ContinuousLinearMap.ext fun a => ?_
    have h := congrArg A (b.sum_repr a)
    rw [map_sum] at h
    simpa using h.symm
  have hd : HasDerivAt
      (fun r => ∑ i, (LinearMap.toContinuousLinearMap (b.coord i)).smulRight (P r (b i)))
      (∑ i, (LinearMap.toContinuousLinearMap (b.coord i)).smulRight (L (b i))) t := by
    refine HasDerivAt.fun_sum fun i _ => ?_
    exact (ContinuousLinearMap.smulRightL ℝ E E
      (LinearMap.toContinuousLinearMap (b.coord i))).hasFDerivAt.comp_hasDerivAt t (h (b i))
  rw [← hs L] at hd
  exact hd.congr_of_eventuallyEq (Filter.Eventually.of_forall fun r => hs (P r))

/-- The parallel families of the proofs move every vector by parallel transport. -/
theorem isParallelAlong_iff {P : ℝ → E →L[ℝ] E} (hc : ∀ t ∈ s, DifferentiableAt ℝ c t) :
    _root_.Riemannian.IsParallelAlong g c P s ↔ ∀ a, IsParallelAlong g c (fun t => P t a) s := by
  refine ⟨fun h a t ht => ⟨hc t ht, h.hasDerivAt_apply ht a⟩, fun h t ht => ?_⟩
  exact hasDerivAt_clm_of_apply fun a => by simpa using (h a t ht).2

/-- The geodesic field of the proofs is the published one. -/
theorem geodesicField_eq : _root_.Riemannian.geodesicField g = geodesicField g :=
  rfl

end Published3.Riemannian
