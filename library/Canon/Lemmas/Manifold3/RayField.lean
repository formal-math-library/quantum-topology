/-
Fields that cancel a gradient-like field along a trajectory.
-/
import Canon.Lemmas.Manifold3.HandlebodyField

/-!
# Fields along the rays of a gradient-like field

In a chart in which a gradient-like field `w` is linear let a trajectory be the ray through the
vector `x`.  In the handlebody `w` is a nonnegative multiple of the constant vector field `2 x` on
this ray only, and there the factor is less than one.  So `w` less a multiple of `2 x`, with a
factor between zero and one that is one on the ray, has no zeros.

## Main definitions

* `Manifold3.ray e x`: the closed ray from the centre of the chart to the vector `x`.
* `Manifold3.rayField e x`: the constant field `2 x`.

## Main results

* `Manifold3.IsRayChart.lt_one_of_apply_eq`: where the two fields are parallel.
-/

open Set Filter Topology
open scoped Manifold ContDiff

noncomputable section

namespace Manifold3

variable {S : Type} {V : Type} [TopologicalSpace V] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) V]

/-- The closed ray of the chart `e` from its centre to the vector `x`. -/
def ray (e : OpenPartialHomeomorph V (EuclideanSpace ℝ (Fin 3))) (x : EuclideanSpace ℝ (Fin 3)) :
    Set V :=
  (fun s : ℝ => e.symm (s • x)) '' Icc 0 1

/-- The vector field with the constant coordinates `2 x` in the chart `e`. -/
def rayField (e : OpenPartialHomeomorph V (EuclideanSpace ℝ (Fin 3)))
    (x : EuclideanSpace ℝ (Fin 3)) (y : V) : TangentSpace (𝓡 3) y :=
  (2 : ℝ) • (mfderiv (𝓡 3) (𝓡 3) e y).inverse x

variable {k : S × ℝ → V} {w : ∀ y : V, TangentSpace (𝓡 3) y} {K : Set S} {c : V} {n : ℕ}
  {e : OpenPartialHomeomorph V (EuclideanSpace ℝ (Fin 3))} {p : S}

/-- The points of the rays depend continuously on the trajectory. -/
theorem IsRayChart.continuousOn_ray [TopologicalSpace S] (h : IsRayChart k w K c n e)
    (hk : Continuous k) :
    ContinuousOn (fun q : ℝ × S => e.symm (q.1 • e (k (q.2, 0)))) (Icc 0 1 ×ˢ K) := by
  refine e.continuousOn_symm.comp (continuousOn_fst.smul ((e.continuousOn.comp
    (hk.comp (continuous_snd.prodMk continuous_const)).continuousOn fun q hq =>
      h.end_mem_source _ hq.2 _ zero_le_one))) fun q hq => ?_
  obtain h0 | h0 := hq.1.1.eq_or_lt
  · simpa [← h0, h.apply_center] using e.map_source h.mem_source
  · have h1 := (Real.log_nonpos h0.le hq.1.2).trans zero_le_one
    have h2 := h.apply_end _ hq.2 _ h1
    rw [Real.exp_log h0] at h2
    exact h2 ▸ e.map_source (h.end_mem_source _ hq.2 _ h1)

/-- The ray is the trajectory up to the time zero with the zero from which it starts. -/
theorem IsRayChart.mem_ray_iff (h : IsRayChart k w K c n e) (hp : p ∈ K) {y : V} :
    y ∈ ray e (e (k (p, 0))) ↔ y = c ∨ ∃ t ≤ 0, k (p, t) = y := by
  have h1 : ∀ t ≤ 0, e.symm (Real.exp t • e (k (p, 0))) = k (p, t) := fun t ht => by
    rw [← h.apply_end p hp t (ht.trans zero_le_one),
      e.left_inv (h.end_mem_source p hp t (ht.trans zero_le_one))]
  have h0 : e.symm 0 = c := by rw [← h.apply_center, e.left_inv h.mem_source]
  constructor
  · rintro ⟨s, hs, rfl⟩
    obtain hs0 | hs0 := hs.1.eq_or_lt
    · exact .inl (by simpa [← hs0] using h0)
    · refine .inr ⟨Real.log s, Real.log_nonpos hs0.le hs.2, ?_⟩
      rw [← h1 _ (Real.log_nonpos hs0.le hs.2), Real.exp_log hs0]
  · rintro (rfl | ⟨t, ht, rfl⟩)
    · exact ⟨0, by simp, by simpa using h0⟩
    · exact ⟨Real.exp t, ⟨(Real.exp_pos t).le, Real.exp_le_one_iff.2 ht⟩, h1 t ht⟩

/-- The derivative of a smooth chart is invertible, with the derivative of the inverse chart as
inverse. -/
private theorem inverse_mfderiv (he : e ∈ IsManifold.maximalAtlas (𝓡 3) ∞ V) {y : V}
    (hy : y ∈ e.source) : (mfderiv (𝓡 3) (𝓡 3) e y).IsInvertible ∧
      (mfderiv (𝓡 3) (𝓡 3) e y).inverse = mfderiv (𝓡 3) (𝓡 3) e.symm (e y) := by
  have hd : e.MDifferentiable (𝓡 3) (𝓡 3) :=
    ⟨(contMDiffOn_of_mem_maximalAtlas he).mdifferentiableOn (by simp),
      (contMDiffOn_symm_of_mem_maximalAtlas he).mdifferentiableOn (by simp)⟩
  exact ⟨⟨hd.mfderiv hy, rfl⟩, ContinuousLinearMap.inverse_equiv (hd.mfderiv hy)⟩

/-- In the chart the field is the constant vector field `2 x`. -/
theorem mfderiv_rayField (he : e ∈ IsManifold.maximalAtlas (𝓡 3) ∞ V) {y : V} (hy : y ∈ e.source)
    (x : EuclideanSpace ℝ (Fin 3)) :
    mfderiv (𝓡 3) (𝓡 3) e y (rayField e x y) = (2 : ℝ) • x :=
  (map_smul (mfderiv (𝓡 3) (𝓡 3) e y) (2 : ℝ) _).trans
    (congrArg _ ((inverse_mfderiv he hy).1.inverse_apply_eq.1 rfl).symm)

/-- The field depends continuously on the vector and the point. -/
theorem continuousOn_rayField [IsManifold (𝓡 3) ∞ V]
    (he : e ∈ IsManifold.maximalAtlas (𝓡 3) ∞ V) :
    ContinuousOn (fun q : EuclideanSpace ℝ (Fin 3) × V =>
      (⟨q.2, rayField e q.1 q.2⟩ : TangentBundle (𝓡 3) V)) (univ ×ˢ e.source) := by
  have hT := (contMDiffOn_symm_of_mem_maximalAtlas he).continuousOn_tangentMapWithin
    (by simp) e.open_target.uniqueMDiffOn
  have hc : ContinuousOn (fun q : EuclideanSpace ℝ (Fin 3) × V =>
      (tangentBundleModelSpaceHomeomorph (𝓡 3)).symm (e q.2, (2 : ℝ) • q.1))
      (univ ×ˢ e.source) :=
    (tangentBundleModelSpaceHomeomorph (𝓡 3)).symm.continuous.comp_continuousOn
      ((e.continuousOn.comp continuousOn_snd fun q hq => hq.2).prodMk
        (continuous_fst.const_smul (2 : ℝ)).continuousOn)
  refine (hT.comp hc fun q hq => e.map_source hq.2).congr fun q hq => ?_
  have h3 : ∀ (y : V) (v v' : EuclideanSpace ℝ (Fin 3)), y = q.2 → v = v' →
      (⟨q.2, v⟩ : TangentBundle (𝓡 3) V) = ⟨y, v'⟩ := by
    rintro y v v' rfl rfl
    rfl
  exact h3 _ _ _ (e.left_inv hq.2) ((congrArg (fun A => (2 : ℝ) • A q.1)
    ((inverse_mfderiv he hq.2).2.trans
      (mfderivWithin_of_isOpen e.open_target (e.map_source hq.2)).symm)).trans
        (map_smul (mfderivWithin (𝓡 3) (𝓡 3) e.symm e.target (e q.2)) (2 : ℝ) _).symm)

/-- **The field of a ray is parallel to the gradient-like field on the ray only.** -/
theorem IsRayChart.lt_one_of_apply_eq (h : IsRayChart k w K c n e) (hp : p ∈ K) {y : V}
    (hy : y ∈ e.source) (hy' : y ∈ (k '' (univ ×ˢ Ioi 0))ᶜ) {g : ℝ} (hg : 0 ≤ g)
    (hgy : w y = g • rayField e (e (k (p, 0))) y) :
    y ∈ ray e (e (k (p, 0))) ∧ g < 1 := by
  have h1 : saddle n (e y) = (g * 2) • e (k (p, 0)) := by
    have h3 := congrArg (g • ·) (mfderiv_rayField h.mem_maximalAtlas hy (e (k (p, 0))))
    rw [← h.apply_field y hy, hgy, map_smul, mul_smul]
    exact h3
  have h2 : e y = (g * 2) • e (k (p, 0)) := by
    have h3 : ∀ x, saddle n (saddle n x) = x := fun x => by
      ext i
      by_cases hi : (i : ℕ) < n <;> simp [saddle, hi]
    rw [← h3 (e y), h1, map_smul, h.saddle_end p hp]
  rw [h.mem_ray_iff hp]
  obtain hg0 | hg0 := hg.eq_or_lt
  · refine ⟨.inl (e.injOn hy h.mem_source ?_), hg0 ▸ zero_lt_one⟩
    rw [h2, ← hg0, zero_mul, zero_smul, h.apply_center]
  · have h4 := h.eq_end p hp y hy (Real.log (g * 2)) (by rw [Real.exp_log (by positivity), h2])
    have h5 : Real.log (g * 2) ≤ 0 := not_lt.1 fun h5 => hy' ⟨(p, _), ⟨trivial, h5⟩, h4.symm⟩
    refine ⟨.inr ⟨_, h5, h4.symm⟩, ?_⟩
    rw [Real.log_nonpos_iff (by positivity)] at h5
    linarith

end Manifold3
