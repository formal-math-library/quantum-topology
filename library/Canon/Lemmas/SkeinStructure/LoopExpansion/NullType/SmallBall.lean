/-
Every link of the 3-sphere is isotopic to one inside any given open set.
-/
import Canon.Lemmas.Knot.Isotopy
import Canon.Lemmas.Knot.SphereLinkProjection
import Canon.Lemmas.Manifold.SphereBoost

/-!
# Pulling a link into an open set

A non-empty open set `W` of the 3-sphere has a point `p` whose antipode is off the link, and the
flow of boosts towards `p` moves everything but this antipode into any neighbourhood of `p`.

## Main statements

* `SkeinStructure.NullType.exists_isotopicB_mem`: a link is isotopic to a link inside `W`.
-/

open scoped Manifold ContDiff RealInnerProductSpace
open Metric Manifold

namespace SkeinStructure.NullType

/-- The square of the distance of a pulled point from the point pulled towards. -/
theorem dist_spherePull_sq {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {v : E}
    (hv : ‖v‖ = 1) (t : ℝ) (y : sphere (0 : E) 1) :
    dist (spherePull hv t y : E) v ^ 2 =
      2 * (Real.exp (-t) * (1 - ⟪v, (y : E)⟫)) /
        (Real.cosh t + Real.sinh t * ⟪v, (y : E)⟫) := by
  have hD := boost_denom_pos hv (Real.cosh_sq_sub_sinh_sq t) (Real.cosh_pos t) y
  rw [dist_eq_norm, norm_sub_sq_real, real_inner_comm, spherePull,
    inner_sphereBoost hv _ _ y, hv, mem_sphere_zero_iff_norm.1 (sphereBoost hv _ _ y).2,
    ← Real.cosh_sub_sinh]
  field_simp
  ring

/-- Pulling long enough moves a set on which the component along `v` is above `-1 + δ` into a
given ball round `v`. -/
theorem exists_forall_dist_spherePull_lt {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {v : E} (hv : ‖v‖ = 1) {δ ε : ℝ} (hδ : 0 < δ) (hε : 0 < ε) :
    ∃ T : ℝ, ∀ y : sphere (0 : E) 1, -1 + δ ≤ ⟪v, (y : E)⟫ →
      dist (spherePull hv T y : E) v < ε := by
  obtain ⟨T, hT0, hT⟩ : ∃ T, 0 ≤ T ∧ 8 / (δ * ε ^ 2) < Real.exp (2 * T) := by
    refine ⟨8 / (δ * ε ^ 2), by positivity, ?_⟩
    have h1 := Real.add_one_le_exp (2 * (8 / (δ * ε ^ 2)))
    have h2 : (0 : ℝ) ≤ 8 / (δ * ε ^ 2) := by positivity
    linarith
  refine ⟨T, fun y hy => ?_⟩
  have hc := (inner_sphere_mem hv y).1
  refine lt_of_pow_lt_pow_left₀ 2 hε.le ?_
  rw [dist_spherePull_sq hv T y]
  have hs : 0 ≤ Real.sinh T := Real.sinh_nonneg_iff.2 hT0
  have hD : δ * Real.exp T / 2 ≤ Real.cosh T + Real.sinh T * ⟪v, (y : E)⟫ := by
    have h2 : δ ≤ 2 := by linarith [(inner_sphere_mem hv y).2]
    have h1 : 0 ≤ Real.exp (-T) * (1 - δ / 2) := mul_nonneg (Real.exp_pos _).le (by linarith)
    have h3 : Real.cosh T + Real.sinh T * (-1 + δ) ≤
        Real.cosh T + Real.sinh T * ⟪v, (y : E)⟫ :=
      add_le_add le_rfl (mul_le_mul_of_nonneg_left hy hs)
    have h4 : Real.cosh T + Real.sinh T * (-1 + δ) =
        δ * Real.exp T / 2 + Real.exp (-T) * (1 - δ / 2) := by
      rw [Real.cosh_eq, Real.sinh_eq]; ring
    linarith
  have hDpos : 0 < δ * Real.exp T / 2 := by positivity
  rw [div_lt_iff₀ (hDpos.trans_le hD)]
  have he : Real.exp (2 * T) * Real.exp (-T) = Real.exp T := by
    rw [← Real.exp_add]; ring_nf
  calc 2 * (Real.exp (-T) * (1 - ⟪v, (y : E)⟫))
      ≤ 4 * Real.exp (-T) := by nlinarith [Real.exp_pos (-T)]
    _ = (8 / (δ * ε ^ 2)) * Real.exp (-T) * (ε ^ 2 * (δ / 2)) := by field_simp; ring
    _ < Real.exp (2 * T) * Real.exp (-T) * (ε ^ 2 * (δ / 2)) := by
        have := Real.exp_pos (-T)
        gcongr
    _ = ε ^ 2 * (δ * Real.exp T / 2) := by rw [he]; ring
    _ ≤ ε ^ 2 * (Real.cosh T + Real.sinh T * ⟪v, (y : E)⟫) :=
        mul_le_mul_of_nonneg_left hD (sq_nonneg ε)

/-- A point of a non-empty open set of the 3-sphere whose antipode is off a link. -/
theorem exists_mem_neg_notMem_carrier {n : ℕ}
    (L : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n)
    {W : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)} (hW : IsOpen W) (hne : W.Nonempty) :
    ∃ p ∈ W, -p ∉ L.carrier := by
  by_contra h
  push Not at h
  obtain ⟨p, hp⟩ := hne
  have hopen : IsOpen ((fun x => -x) ⁻¹' W) := hW.preimage continuous_neg
  have hsub : (fun x => -x) ⁻¹' W ⊆ interior L.carrier :=
    interior_maximal (fun x hx => by simpa using h (-x) hx) hopen
  simpa [L.interior_carrier_sphere] using hsub (show -p ∈ (fun x => -x) ⁻¹' W by simpa using hp)

/-- The pulls towards a point are diffeomorphisms. -/
theorem exists_diffeomorph_spherePull {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {k : ℕ} [Fact (Module.finrank ℝ E = k + 1)] {v : E} (hv : ‖v‖ = 1) :
    ∃ Φ : ℝ → sphere (0 : E) 1 ≃ₘ^∞⟮𝓡 k, 𝓡 k⟯ sphere (0 : E) 1,
      ∀ t y, Φ t y = spherePull hv t y := by
  refine ⟨fun t =>
    { toFun := spherePull hv t
      invFun := spherePull hv (-t)
      left_inv := fun y => by rw [← spherePull_add, neg_add_cancel, spherePull_zero]
      right_inv := fun y => by rw [← spherePull_add, add_neg_cancel, spherePull_zero]
      contMDiff_toFun :=
        (contMDiff_spherePull hv).comp (contMDiff_const.prodMk contMDiff_id)
      contMDiff_invFun :=
        (contMDiff_spherePull hv).comp (contMDiff_const.prodMk contMDiff_id) },
    fun t y => rfl⟩

/-- A pull by a smooth time of a smooth map is smooth. -/
theorem contMDiff_spherePull_comp {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {k : ℕ} [Fact (Module.finrank ℝ E = k + 1)] {v : E} (hv : ‖v‖ = 1) {F H X : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace H] {J : ModelWithCorners ℝ F H}
    [TopologicalSpace X] [ChartedSpace H X] {f : X → ℝ} {g : X → sphere (0 : E) 1}
    (hf : ContMDiff J 𝓘(ℝ, ℝ) ∞ f) (hg : ContMDiff J (𝓡 k) ∞ g) :
    ContMDiff J (𝓡 k) ∞ fun x => spherePull hv (f x) (g x) :=
  (contMDiff_spherePull hv).comp (hf.prodMk hg)

/-- A link of the 3-sphere is isotopic to its pulls. -/
theorem exists_isotopicB_spherePull {n : ℕ}
    (L : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n)
    {v : EuclideanSpace ℝ (Fin 4)} (hv : ‖v‖ = 1) (T : ℝ) :
    ∃ L' : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n,
      L.IsotopicB L' ∧ ∀ i t, L' i t = spherePull hv T (L i t) := by
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 3 + 1) :=
    ⟨finrank_euclideanSpace_fin⟩
  obtain ⟨Φ, hΦ⟩ := exists_diffeomorph_spherePull (k := 3) hv
  refine ⟨L.mapDiffeo (Φ T), ⟨fun u => L.mapDiffeo (Φ (T * u)), fun i => ?_, ?_, ?_⟩,
    fun i t => ?_⟩
  · simp only [Knot.Link.mapDiffeo_apply, hΦ]
    have h1 : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) ∞ (fun q : ℝ × ℝ => T * q.1) :=
      (contDiff_const.mul contDiff_id : ContDiff ℝ ∞ fun x : ℝ => T * x).contMDiff.comp
        contMDiff_fst
    have h2 : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) (𝓡 3) ∞ (fun q : ℝ × ℝ => L i q.2) :=
      (L.contMDiff i).comp contMDiff_snd
    exact contMDiff_spherePull_comp hv h1 h2
  · exact Knot.Link.ext fun i t => by simp [hΦ, spherePull_zero]
  · simp
  · rw [Knot.Link.mapDiffeo_apply, hΦ]

/-- **Every link of the 3-sphere is isotopic to one inside a given non-empty open set.** -/
theorem exists_isotopicB_mem {n : ℕ}
    (L : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n)
    {W : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)} (hW : IsOpen W) (hne : W.Nonempty) :
    ∃ L' : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n,
      L.IsotopicB L' ∧ ∀ i t, L' i t ∈ W := by
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 3 + 1) :=
    ⟨finrank_euclideanSpace_fin⟩
  obtain ⟨p, hpW, hp⟩ := exists_mem_neg_notMem_carrier L hW hne
  have hv : ‖(p : EuclideanSpace ℝ (Fin 4))‖ = 1 := mem_sphere_zero_iff_norm.1 p.2
  obtain ⟨δ, hδ, hfar⟩ : ∃ δ > 0, ∀ y ∈ L.carrier,
      -1 + δ ≤ ⟪(p : EuclideanSpace ℝ (Fin 4)), (y : EuclideanSpace ℝ (Fin 4))⟫ := by
    rcases L.carrier.eq_empty_or_nonempty with h | h
    · exact ⟨1, one_pos, fun y hy => by simp [h] at hy⟩
    · obtain ⟨y, hy, hmin⟩ := L.isClosed_carrier.isCompact.exists_isMinOn h
        (f := fun y => ⟪(p : EuclideanSpace ℝ (Fin 4)), (y : EuclideanSpace ℝ (Fin 4))⟫)
        (continuous_const.inner continuous_subtype_val).continuousOn
      refine ⟨⟪(p : EuclideanSpace ℝ (Fin 4)), (y : EuclideanSpace ℝ (Fin 4))⟫ + 1, ?_,
        fun z hz => by simpa using hmin hz⟩
      rcases (inner_sphere_mem hv y).1.lt_or_eq with h1 | h1
      · linarith
      · refine absurd ?_ (ne_of_mem_of_not_mem hy hp)
        refine Subtype.ext ?_
        have h2 : ‖(y : EuclideanSpace ℝ (Fin 4)) + p‖ ^ 2 = 0 := by
          rw [norm_add_sq_real, mem_sphere_zero_iff_norm.1 y.2, hv, real_inner_comm, ← h1]
          norm_num
        simpa [eq_neg_iff_add_eq_zero] using h2
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hW p hpW
  obtain ⟨T, hT⟩ := exists_forall_dist_spherePull_lt hv hδ hε
  obtain ⟨L', hL', happ⟩ := exists_isotopicB_spherePull L hv T
  refine ⟨L', hL', fun i t => ?_⟩
  rw [happ]
  exact hball (mem_ball.2 (hT _ (hfar _ (Set.mem_iUnion.2 ⟨i, t, rfl⟩))))

end SkeinStructure.NullType
