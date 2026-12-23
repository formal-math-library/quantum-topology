import Canon.Other.Proofs.Lemmas.Manifold.Surface.ProjectiveBand
import Canon.Other.Proofs.Lemmas.Manifold.TopologicalOrientability

/-!
# The projective plane is not orientable

Half a turn along the band round the line at height zero reverses the heights, so a chart carried
once round it comes back mirrored.
-/

noncomputable section

open Set Metric Topology Filter

namespace Canon.RealProjectivePlane

open Canon.Witnesses.ProjectiveBand

/-- The reflection of the plane in the first axis. -/
private def flipSecond : EuclideanSpace ℝ (Fin 2) ≃L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  (Submodule.reflection (ℝ ∙ (EuclideanSpace.single 1 1 : EuclideanSpace ℝ (Fin 2)))ᗮ)
    |>.toContinuousLinearEquiv

/-- The projective plane is not orientable. -/
theorem not_isOrientableManifold : ¬ IsOrientableManifold 2 RealProjectivePlane := by
  let U : Set (EuclideanSpace ℝ (Fin 2)) := {v | v 1 ∈ Ioo (-1 : ℝ) 1}
  let zero : Ioo (-1 : ℝ) 1 := ⟨0, by norm_num⟩
  let φ : EuclideanSpace ℝ (Fin 2) → RealProjectivePlane := fun v =>
    bandProj (v 0, if h : v 1 ∈ Ioo (-1 : ℝ) 1 then ⟨v 1, h⟩ else zero)
  have hU : IsOpen U := isOpen_Ioo.preimage (PiLp.continuous_apply 2 _ 1)
  have hφ : IsLocalHomeomorphOn φ U := by
    let r : U → ℝ × Ioo (-1 : ℝ) 1 := fun v => (v.1 0, ⟨v.1 1, v.2⟩)
    let rh : U ≃ₜ ℝ × Ioo (-1 : ℝ) 1 :=
      { toFun := r
        invFun := fun q => ⟨!₂[q.1, q.2.1], by simp [U, q.2.2.1, q.2.2.2]⟩
        left_inv := fun v => by
          refine Subtype.ext (PiLp.ext fun i => ?_)
          fin_cases i <;> simp [r]
        right_inv := fun q => by simp [r]
        continuous_toFun := by fun_prop
        continuous_invFun := by
          refine Continuous.subtype_mk ((PiLp.continuous_toLp 2 _).comp
            (continuous_pi fun i => ?_)) _
          fin_cases i <;> simp <;> fun_prop }
    have hproj : IsLocalHomeomorph fun v : U => bandProj (r v) := by
      have hexp : IsLocalHomeomorph fun q : ℝ × Ioo (-1 : ℝ) 1 => (Circle.exp q.1, q.2) :=
        IsLocalHomeomorph.mk _ fun q => by
          obtain ⟨e, he, hee⟩ := isLocalHomeomorph_circleExp q.1
          exact ⟨e.prod (OpenPartialHomeomorph.refl _), ⟨he, mem_univ _⟩,
            fun p _ => Prod.ext (congrFun hee p.1) rfl⟩
      have : IsLocalHomeomorph bandProj :=
        isLocalHomeomorph_mk.comp (isOpenEmbedding_band.isLocalHomeomorph.comp hexp)
      exact this.comp rh.isLocalHomeomorph
    have hres : U.domRestrict φ = fun v : U => bandProj (r v) := funext fun v => by
      simp only [Set.domRestrict, φ, r, dif_pos (show v.1 1 ∈ Ioo (-1 : ℝ) 1 from v.2)]
    refine IsLocalHomeomorphOn.mk φ U fun v hv => ?_
    obtain ⟨c, hc, hceq⟩ := hproj ⟨v, hv⟩
    let V : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin 2)) := ⟨U, hU⟩
    have : Nonempty V := ⟨⟨v, hv⟩⟩
    let j := V.openPartialHomeomorphSubtypeCoe this
    have hj : ∀ u : U, j.symm u = u := fun u => j.left_inv (mem_univ u)
    refine ⟨j.symm.trans c, ⟨?_, ?_⟩, fun w hw => ?_⟩
    · change v ∈ j.target
      simpa [j, V] using hv
    · change j.symm v ∈ c.source
      rw [show j.symm v = ⟨v, hv⟩ from hj ⟨v, hv⟩]
      exact hc
    · have hwU : w ∈ U := by simpa [j, V] using hw.1
      change φ w = c (j.symm w)
      rw [show j.symm w = ⟨w, hwU⟩ from hj ⟨w, hwU⟩, ← hceq]
      exact congrFun hres ⟨w, hwU⟩
  have hdet : (flipSecond : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)).det < 0 := by
    change LinearMap.det (Submodule.reflection _).toLinearMap < 0
    rw [Submodule.det_reflection, Submodule.orthogonal_orthogonal,
      finrank_span_singleton (by simp)]
    norm_num
  let a : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 Real.pi
  have hT : ∀ v, (flipSecond v + a) 0 = v 0 + Real.pi ∧ (flipSecond v + a) 1 = -v 1 := fun v => by
    constructor <;>
      simp [flipSecond, a, Submodule.reflection_orthogonal,
        Submodule.reflection_singleton_apply, EuclideanSpace.inner_single_left]
    ring
  have hdeck : ∀ v ∈ U, φ (flipSecond v + a) = φ v := fun v hv => by
    have h1 : -v 1 ∈ Ioo (-1 : ℝ) 1 := ⟨by linarith [hv.2], by linarith [hv.1]⟩
    simp only [φ, (hT v).1, (hT v).2, dif_pos h1, dif_pos (show v 1 ∈ Ioo (-1 : ℝ) 1 from hv)]
    exact bandProj_twist _ _ _ rfl
  have hpre : IsPreconnected U :=
    ((convex_Ioo (-1 : ℝ) 1).linear_preimage (EuclideanSpace.proj 1).toLinearMap).isPreconnected
  refine not_isOrientableManifold_of_reversing_map hU hpre hφ
    (fun v _ => by rw [isClosedTopologicalManifold.interior_eq_univ]; trivial)
    (T := fun v => flipSecond v + a) (p := 0) (by simp [U]) (by simp [U, a])
    (flipSecond.continuous.add continuous_const).continuousAt flipSecond hdet
    (hasLocalClass_of_hasFDerivAt (flipSecond.hasFDerivAt.add_const a)
      (Eventually.of_forall fun v => (flipSecond.continuous.add continuous_const).continuousAt))
    ((hU.eventually_mem (by simp [U])).mono hdeck)

end Canon.RealProjectivePlane

end
