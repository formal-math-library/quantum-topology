/-
Smooth ambient isotopy of links against the classes of links of a pattern.
-/
import Canon.Knot.SmoothAmbient
import Canon.Knot.Standard
import Canon.Lemmas.Knot.TubeExistence
import Canon.Lemmas.Knot.TubeTopology
import Canon.Topology.Knot.FiniteType.WeightSystem

/-!
# Smooth ambient isotopy and the classes of links of a pattern

The library moves links in two ways.  `Knot.SmoothAmbientIsotopic` moves a map into a manifold by
a smooth family of diffeomorphisms; `LinkPattern.Link.isotopyClass` is the class of a tame link
under the families of homeomorphisms that fix the boundary.  In a manifold without boundary the
first relation implies equality of the classes, and it is strictly finer: bending the plane of a
round circle along a line gives a circle with two corners, which lies in the class of the round
circle but is not the image of a smooth map under a diffeomorphism.

* `SharedLemmasB.isotopyClass_eq_of_smoothAmbientIsotopic`: smoothly isotopic links have one class.
* `SharedLemmasB.patternLink`: a smooth link with a tubular neighbourhood, as a link of the pattern
  with as many circles and no arcs.
* `SharedLemmasB.isotopyClass_patternLink_eq`: its class depends only on the link up to smooth
  ambient isotopy.
* `SharedLemmasB.exists_isotopyClass_eq_not_smoothAmbientIsotopic`: the converse fails for links
  that are not smooth.
-/

open Set unitInterval
open scoped Manifold ContDiff

noncomputable section

namespace SharedLemmasB

section General

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {𝓜 : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {P : LinkPattern 𝓜 M}

/-- In a manifold without boundary, two links of a pattern that are related by a smooth ambient
isotopy have the same isotopy class. -/
theorem isotopyClass_eq_of_smoothAmbientIsotopic (hM : 𝓜.boundary M = ∅) {γ γ' : P.Link}
    (h : Knot.SmoothAmbientIsotopic 𝓜 γ.toFun γ'.toFun) : γ.isotopyClass = γ'.isotopyClass := by
  obtain ⟨-, -, ψ, hψ, h0, h1⟩ := h
  refine Quot.sound ⟨⟨ψ 1, (ψ 1).continuous⟩, ⟨?_⟩, ContinuousMap.ext fun x => congrFun h1 x⟩
  exact
    { toFun := fun p => ψ p.1 p.2
      continuous_toFun := hψ.continuous.comp (by fun_prop : Continuous fun p : I × M =>
        ((p.1 : ℝ), p.2))
      map_zero_left := fun x => by
        show ψ ((0 : I) : ℝ) x = x
        rw [Icc.coe_zero, h0]
        rfl
      map_one_left := fun x => by
        show ψ ((1 : I) : ℝ) x = ψ 1 x
        rw [Icc.coe_one]
      prop' := fun t => ⟨⟨(ψ t).toHomeomorph, rfl⟩, fun x hx => by
        rw [hM] at hx
        exact hx.elim⟩ }

/-- The image of a link under a homeomorphism of a manifold without boundary is a link of the same
pattern. -/
def moveLink (hM : 𝓜.boundary M = ∅) (γ : P.Link) (e : M ≃ₜ M) : P.Link where
  toFun := (e : C(M, M)).comp γ.toFun
  toFun_boundaryPoint i := absurd (P.endpoint_mem i) (by rw [hM]; exact notMem_empty _)
  mem_interior x _ := by
    rw [← ModelWithCorners.compl_boundary, hM]
    exact notMem_empty _
  tame := by
    obtain ⟨T, hT, hc, -⟩ := γ.tame
    exact ⟨(e : C(M, M)).comp T, e.injective.comp hT, fun x => congrArg e (hc x),
      fun i => absurd (P.endpoint_mem i) (by rw [hM]; exact notMem_empty _)⟩

end General

section Smooth

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] {n : ℕ}

/-- A point of the source of the pattern of `n` circles, as a point of one of `n` circles. -/
def patternPoint : C((LinkPattern.ofCircles n : LinkPattern (𝓡 3) M).Source, Fin n × Circle) where
  toFun := Sum.elim (fun x => (x.1, x.2)) fun x => x.1.elim
  continuous_toFun := continuous_sum_dom.2
    ⟨continuous_sigma fun _ => continuous_const.prodMk continuous_id, continuous_sigma fun e =>
      e.elim⟩

/-- A point of the source is determined by its circle and its place there. -/
theorem patternPoint_injective : Function.Injective (patternPoint (M := M) (n := n)) := by
  rintro (⟨i, z⟩ | ⟨e, -⟩) (⟨j, z'⟩ | ⟨e', -⟩) h
  · have h' : (i, z) = (j, z') := h
    cases h'
    rfl
  · exact Empty.elim e'
  · exact Empty.elim e
  · exact Empty.elim e

variable {L L' : Knot.Link (𝓡 3) M n}

/-- The tubes of a link as one map of the solid tori over its circles. -/
def tubeMap (T : Knot.Tube L) : C(Fin n × Circle × ℂ, M) where
  toFun p := T p.1 (Complex.arg (p.2.1 : ℂ), p.2.2)
  continuous_toFun := continuous_prod_of_discrete_left.2 fun i => by
    simpa using T.continuous_apply_int_mul_arg i 1

/-- The tubes of a link are disjoint and embedded. -/
theorem tubeMap_injective (T : Knot.Tube L) : Function.Injective (tubeMap T) := by
  rintro ⟨i, z, w⟩ ⟨j, z', w'⟩ h
  obtain ⟨rfl, rfl, k, hk⟩ := T.injective h
  have hz : z = z' := by
    rw [← Circle.exp_arg z, ← Circle.exp_arg z']
    exact Circle.exp_eq_exp.2 ⟨k, by linarith⟩
  rw [hz]

/-- A smooth link with a tubular neighbourhood, as a link of the pattern of its circles: the point
`exp (i t)` of the `i`-th circle is sent to the point with parameter `t` of the `i`-th
component, and the tube thickens the link. -/
def patternLink (T : Knot.Tube L) : (LinkPattern.ofCircles n : LinkPattern (𝓡 3) M).Link where
  toFun := ⟨fun x => tubeMap T ((patternPoint x).1, (patternPoint x).2, 0), by fun_prop⟩
  toFun_boundaryPoint e := Empty.elim e.1
  mem_interior x _ := by
    rw [ModelWithCorners.interior_eq_univ]
    exact mem_univ _
  tame := by
    refine ⟨⟨fun q => tubeMap T ((patternPoint q.1).1, (patternPoint q.1).2,
      ⟨(q.2.1 : ℝ) - 1 / 2, (q.2.2 : ℝ) - 1 / 2⟩), ?_⟩, ?_, fun x => ?_, fun e => Empty.elim e.1⟩
    · have hc : Continuous fun q : I × I => (⟨(q.1 : ℝ) - 1 / 2, (q.2 : ℝ) - 1 / 2⟩ : ℂ) :=
        Complex.equivRealProdCLM.symm.continuous.comp
          (by fun_prop : Continuous fun q : I × I => ((q.1 : ℝ) - 1 / 2, (q.2 : ℝ) - 1 / 2))
      have hp : Continuous fun q : (LinkPattern.ofCircles n : LinkPattern (𝓡 3) M).Source × I × I =>
        patternPoint q.1 := patternPoint.continuous.comp continuous_fst
      exact (tubeMap T).continuous.comp ((continuous_fst.comp hp).prodMk
        ((continuous_snd.comp hp).prodMk (hc.comp continuous_snd)))
    · rintro ⟨x, s, u⟩ ⟨x', s', u'⟩ h
      have h' := tubeMap_injective T h
      simp only [Prod.mk.injEq, Complex.mk.injEq] at h'
      obtain ⟨h1, h2, h3, h4⟩ := h'
      have hx : x = x' := patternPoint_injective (Prod.ext h1 h2)
      have hs : s = s' := Subtype.ext (by linarith)
      have hu : u = u' := Subtype.ext (by linarith)
      rw [hx, hs, hu]
    · show tubeMap T _ = tubeMap T _
      congr 3
      exact Complex.ext (by norm_num) (by norm_num)

/-- The link of the pattern runs through the smooth link. -/
theorem patternLink_apply (T : Knot.Tube L) (i : Fin n) (t : ℝ) :
    (patternLink T).toFun (.inl ⟨i, Circle.exp t⟩) = L i t :=
  (T.apply_arg_exp i t 0).trans (T.core i t)

/-- The class of a smooth link does not depend on the tubular neighbourhood, and does not change
under smooth ambient isotopies of the link. -/
theorem isotopyClass_patternLink_eq (T : Knot.Tube L) (T' : Knot.Tube L')
    (h : Knot.SmoothAmbientIsotopic (𝓡 3) (fun p : Fin n × ℝ => L p.1 p.2)
      fun p : Fin n × ℝ => L' p.1 p.2) :
    (patternLink T).isotopyClass = (patternLink T').isotopyClass := by
  refine isotopyClass_eq_of_smoothAmbientIsotopic
    (ModelWithCorners.Boundaryless.boundary_eq_empty) ?_
  obtain ⟨h1, h2, ψ, hψ, h0, h3⟩ := h
  refine ⟨h1, h2, ψ, hψ, h0, funext fun x => ?_⟩
  obtain ⟨i, z⟩ | ⟨e, -⟩ := x
  · obtain ⟨t, rfl⟩ : ∃ t, Circle.exp t = z := ⟨_, Circle.exp_arg z⟩
    exact (congrArg (ψ 1) (patternLink_apply T i t)).trans
      ((congrFun h3 (i, t)).trans (patternLink_apply T' i t).symm)
  · exact Empty.elim e

end Smooth

section Bent

/-- The shear of `ℝ³` that lifts a point by `s` times its distance from the plane `x₁ = 0`. -/
def creaseShear (s : ℝ) : EuclideanSpace ℝ (Fin 3) ≃ₜ EuclideanSpace ℝ (Fin 3) where
  toFun x := x + (s * |x 1|) • EuclideanSpace.single 2 1
  invFun x := x - (s * |x 1|) • EuclideanSpace.single 2 1
  left_inv x := by simp
  right_inv x := by simp
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

/-- Two links of `ℝ³` with one class need not be related by a smooth ambient isotopy: a round
circle and the same circle bent along a diameter. -/
theorem exists_isotopyClass_eq_not_smoothAmbientIsotopic :
    ∃ γ γ' : (LinkPattern.ofCircles 1 : LinkPattern (𝓡 3) (EuclideanSpace ℝ (Fin 3))).Link,
      γ.isotopyClass = γ'.isotopyClass ∧
        ¬ Knot.SmoothAmbientIsotopic (𝓡 3) γ.toFun γ'.toFun := by
  obtain ⟨T⟩ := Knot.Tube.nonempty Knot.unknot
  have hM : (𝓡 3).boundary (EuclideanSpace ℝ (Fin 3)) = ∅ :=
    ModelWithCorners.Boundaryless.boundary_eq_empty
  refine ⟨patternLink T, moveLink hM (patternLink T) (creaseShear 1), Quot.sound ?_, ?_⟩
  · refine ⟨(creaseShear 1 : C(EuclideanSpace ℝ (Fin 3), EuclideanSpace ℝ (Fin 3))), ⟨?_⟩, rfl⟩
    exact
      { toFun := fun p => creaseShear p.1 p.2
        continuous_toFun := by
          show Continuous fun p : I × EuclideanSpace ℝ (Fin 3) =>
            p.2 + ((p.1 : ℝ) * |p.2 1|) • EuclideanSpace.single 2 1
          fun_prop
        map_zero_left := fun x => by simp [creaseShear]
        map_one_left := fun x => by simp [creaseShear]
        prop' := fun t => ⟨⟨creaseShear t, rfl⟩, fun x hx => by
          rw [hM] at hx
          exact hx.elim⟩ }
  · rintro ⟨-, -, ψ, -, -, h⟩
    have h1 : ∀ t, ψ 1 (Knot.unknotCurve t) = creaseShear 1 (Knot.unknotCurve t) := fun t => by
      have h2 := congrFun h (.inl ⟨(0 : Fin 1), Circle.exp t⟩)
      have h3 : (patternLink T).toFun (.inl ⟨(0 : Fin 1), Circle.exp t⟩) = Knot.unknotCurve t :=
        patternLink_apply T 0 t
      rw [← h3]
      exact h2
    have h2 : ContDiff ℝ ∞ fun t => ψ 1 (Knot.unknotCurve t) :=
      (contMDiff_iff_contDiff.1 (ψ 1).contMDiff).comp Knot.contDiff_unknotCurve
    have h3 : ∀ t, |Real.sin t| = ψ 1 (Knot.unknotCurve t) 2 := fun t => by
      rw [h1]
      simp [creaseShear, Knot.unknotCurve]
    have h4 : Differentiable ℝ fun t => |Real.sin t| := by
      rw [funext h3]
      exact differentiable_euclidean.1 (h2.differentiable (by simp)) 2
    have h5 : DifferentiableAt ℝ (fun u => |Real.sin (Real.arcsin u)|) 0 :=
      (h4 (Real.arcsin 0)).comp 0 (Real.differentiableAt_arcsin.2 ⟨by norm_num, by norm_num⟩)
    refine not_differentiableAt_abs_zero (h5.congr_of_eventuallyEq ?_)
    filter_upwards [Ioo_mem_nhds (show (-1 : ℝ) < 0 by norm_num) one_pos] with u hu
    rw [Real.sin_arcsin hu.1.le hu.2.le]

end Bent

end SharedLemmasB
