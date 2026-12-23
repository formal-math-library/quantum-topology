import Canon.Lemmas.Analysis.InnerProductSpace.ProjectionTurn
import Canon.Lemmas.Tangle.Higher.ToBordPoint

/-!
# The framed point of the line with a loop of normal lines

The point of the line, spread out in one more direction, has besides the constant framing the one
whose normal line makes half a turn.  Both the first and the last line are the base line, but the
transport along the complements reverses the tangent direction.

## Main definitions and results

* `HigherTangle.TangSimplex.turnedPoint k l`: the point with this framing.
* `HigherTangle.TangSimplex.exists_tangentFrame_turnedPoint`: its tangential framing is negative.
-/

namespace HigherTangle

open HigherBord Module
open scoped InnerProductSpace

/-- The unit vector at angle `π t` from the direction of the point's line. -/
noncomputable def turnNormal (t : ℝ) : EuclideanSpace ℝ (Fin 0 ⊕ Fin (1 + 1)) :=
  Real.cos (Real.pi * t) • EuclideanSpace.single (Sum.inr 0) 1 +
    Real.sin (Real.pi * t) • EuclideanSpace.single (Sum.inr 1) 1

/-- The turning vectors have norm one. -/
theorem norm_turnNormal (t : ℝ) : ‖turnNormal t‖ = 1 := by
  rw [EuclideanSpace.norm_eq, Fintype.sum_sum_type, Fin.sum_univ_two]
  simp [turnNormal]

/-- The turning vectors depend continuously on the time. -/
theorem continuous_turnNormal : Continuous turnNormal := by
  unfold turnNormal
  fun_prop

/-- The inner product with a turning vector. -/
theorem inner_turnNormal (t : ℝ) (v : EuclideanSpace ℝ (Fin 0 ⊕ Fin (1 + 1))) :
    ⟪turnNormal t, v⟫_ℝ =
      Real.cos (Real.pi * t) * v (Sum.inr 0) + Real.sin (Real.pi * t) * v (Sum.inr 1) := by
  simp [turnNormal, inner_add_left, inner_smul_left, EuclideanSpace.inner_single_left]

/-- The base plane of a point of the line is the first axis. -/
theorem span_turnNormal_zero : (ℝ ∙ turnNormal 0) = basePlane 0 1 1 := by
  have h1 : (Fin.natAdd 1 (0 : Fin 1) : Fin (1 + 1)) = 1 := rfl
  ext v
  rw [Submodule.mem_span_singleton]
  constructor
  · rintro ⟨c, rfl⟩ j
    obtain rfl : j = 0 := Subsingleton.elim _ _
    simp [turnNormal]
  · intro hv
    have h0 := hv 0
    rw [h1] at h0
    refine ⟨v (Sum.inr 0), ?_⟩
    refine PiLp.ext fun i => ?_
    rcases i with a | b
    · exact a.elim0
    · fin_cases b <;> simp [turnNormal, h0]

/-- After half a turn the line is the first axis again. -/
theorem span_turnNormal_one : (ℝ ∙ turnNormal 1) = basePlane 0 1 1 := by
  have h : turnNormal 1 = -turnNormal 0 := by
    ext i
    simp [turnNormal]
  rw [h, ← span_turnNormal_zero, Submodule.span_singleton_eq_span_singleton]
  exact ⟨-1, by simp⟩

/-- The turning line as a point of the Grassmannian. -/
noncomputable def turnLine (t : ℝ) :
    RealGrassmannian (0 + 1) (EuclideanSpace ℝ (Fin 0 ⊕ Fin (1 + 1))) :=
  ⟨(ℝ ∙ turnNormal t).starProjection, isStarProjection_starProjection, by
    rw [Submodule.range_starProjection]
    exact finrank_span_singleton fun h => one_ne_zero ((norm_turnNormal t).symm.trans (by simp [h]))⟩

/-- The turning line moves continuously. -/
theorem continuous_turnLine : Continuous turnLine := by
  exact Continuous.subtype_mk
    (ProjectionPath.continuous_starProjection_unit continuous_turnNormal norm_turnNormal) _

/-- The framed point of the line with the framing that makes half a turn. -/
noncomputable def TangSimplex.turnedPoint (k : Fin (1 + 1) → ℕ) (l : ℕ) :
    TangSimplex 0 1 1 k l where
  toPBordSimplex := (TangSimplex.point 0 1 1 k l).toPBordSimplex
  framing s := Framing.ofEuclidean (exists_isLocalEquation_fibre_pointSet _ s)
    (fun _ t => turnLine t)
    (continuous_turnLine.comp (continuous_subtype_val.comp continuous_snd))
    (fun x => by
      refine (Submodule.range_starProjection _).trans ?_
      refine Eq.trans ?_ ((congrArg Submodule.orthogonal
        (tangentSpace_fibre_pointSet _ s x.1 x.2)).trans orthogonal_ker_fibrePointMap).symm
      simpa using span_turnNormal_zero)
    fun _ => (Submodule.range_starProjection _).trans (by simpa using span_turnNormal_one)
  continuous_framing := continuous_turnLine.comp (continuous_subtype_val.comp continuous_snd)

variable {K : Fin (1 + 1) → SimplexCategory} {l : ℕ}

/-- The transport along the half turn reads the last direction negatively. -/
theorem TangSimplex.exists_tangentFrame_turnedPoint :
    ∃ a : ℝ, 0 < a ∧ ∀ x : (TangSimplex.turnedPoint (fun i => (K i).len) l).M,
      (TangSimplex.turnedPoint (fun i => (K i).len) l).tangentFrame (m := 1) (k := 1) x
        (0, Pi.single 1 1) 0 = -a := by
  let d : ℝ → EuclideanSpace ℝ (Fin 0 ⊕ Fin (1 + 1)) := fun t => turnNormal (t + 1 / 2)
  have hi : ∀ s t, ⟪d s, d t⟫_ℝ = Real.cos (Real.pi * (s - t)) := fun s t => by
    rw [inner_turnNormal, show Real.pi * (s - t) =
      Real.pi * (s + 1 / 2) - Real.pi * (t + 1 / 2) by ring, Real.cos_sub]
    simp [d, turnNormal]
  obtain ⟨a, ha, h⟩ := ProjectionPath.exists_transport_turn (d := d)
    (continuous_turnNormal.comp (continuous_id.add continuous_const))
    (fun _ => norm_turnNormal _) hi
  refine ⟨a, ha, fun x => ?_⟩
  have hP : ∀ t : unitInterval, (TangSimplex.turnedPoint (fun i => (K i).len) l).complPath
      (m := 1) (k := 1) x t = (ℝ ∙ d (t : ℝ)).starProjection := fun t => by
    change 1 - (ℝ ∙ turnNormal (t : ℝ)).starProjection = _
    have hc : Real.cos (Real.pi * ((t : ℝ) + 1 / 2)) = -Real.sin (Real.pi * (t : ℝ)) := by
      rw [show Real.pi * ((t : ℝ) + 1 / 2) = Real.pi * (t : ℝ) + Real.pi / 2 by ring,
        Real.cos_add_pi_div_two]
    have hs : Real.sin (Real.pi * ((t : ℝ) + 1 / 2)) = Real.cos (Real.pi * (t : ℝ)) := by
      rw [show Real.pi * ((t : ℝ) + 1 / 2) = Real.pi * (t : ℝ) + Real.pi / 2 by ring,
        Real.sin_add_pi_div_two]
    ext v i
    rw [sub_apply, one_apply_eq_self,
      Submodule.starProjection_unit_singleton ℝ (norm_turnNormal _),
      Submodule.starProjection_unit_singleton ℝ (norm_turnNormal _)]
    rcases i with j | j
    · exact j.elim0
    · simp only [one_div] at hc hs
      simp only [inner_turnNormal, one_div]
      fin_cases j <;>
        simp [turnNormal, hc, hs] <;>
        linear_combination (-v (Sum.inr _)) * Real.sin_sq_add_cos_sq (Real.pi * (t : ℝ))
  change (ProjectionPath.transport ((TangSimplex.turnedPoint (fun i => (K i).len) l).complPath
    (m := 1) (k := 1) x) (euclid 0 (1 + 1) (0, Pi.single 1 1)))
      (Sum.inr (Fin.natAdd 1 (0 : Fin 1))) = _
  rw [funext hP]
  have he : euclid 0 (1 + 1) (0, Pi.single 1 1) = d 0 := by
    ext i
    rcases i with j | j
    · exact j.elim0
    · fin_cases j <;> simp [d, turnNormal, euclid, show Real.pi * (2 : ℝ)⁻¹ = Real.pi / 2 by ring]
  rw [he, h]
  have h1 : (d 1) (Sum.inr (Fin.natAdd 1 (0 : Fin 1))) = -1 := by
    simp [d, turnNormal,
      show Real.pi * (1 + (2 : ℝ)⁻¹) = Real.pi / 2 + Real.pi by ring, Real.sin_add_pi]
  rw [PiLp.smul_apply, h1, smul_eq_mul, mul_neg_one]

end HigherTangle
