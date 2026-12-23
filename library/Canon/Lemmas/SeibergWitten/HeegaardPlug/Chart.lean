/-
Charts from injective local diffeomorphisms, and the lines of the ellipsoid as coordinates.
-/
import Canon.Lemmas.Manifold.InteriorInverse
import Canon.Lemmas.Manifold.LocalDiffeomorphSymm
import Canon.Lemmas.SeibergWitten.HeegaardPlug.Ellipsoid

/-!
# Coordinates along the lines of the ellipsoid

* `SeibergWitten.HeegaardPlug.exists_isSmoothChart`: injective local diffeomorphisms are charts.
* `SeibergWitten.HeegaardPlug.Ellipsoid.isLocalDiffeomorphAt_line`: the lines of the ellipsoid are
  local coordinates.
-/

open Filter Function Manifold Metric Set Topology
open scoped ContDiff Manifold

noncomputable section

namespace SeibergWitten.HeegaardPlug

/-- Injective local diffeomorphisms are charts. -/
theorem exists_isSmoothChart {E H E' H' A B : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [NormedAddCommGroup E'] [NormedSpace ℝ E']
    [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'} [TopologicalSpace A] [ChartedSpace H A]
    [Nonempty A] [TopologicalSpace B] [ChartedSpace H' B] {f : A → B} {U : Set A} (hU : IsOpen U)
    (hinj : InjOn f U) (hf : ∀ x ∈ U, IsLocalDiffeomorphAt I I' ∞ f x) :
    ∃ g : OpenPartialHomeomorph A B, IsSmoothChart I I' g ∧ g.source = U ∧ ⇑g = f := by
  have ho : IsOpenMap (U.domRestrict f) := by
    refine isOpenMap_iff_nhds_le.2 fun x => ?_
    obtain ⟨Φ, hx, hΦ⟩ := hf x x.2
    have h : map (U.domRestrict f) (𝓝 x) = 𝓝 (f x) := by
      rw [show U.domRestrict f = f ∘ Subtype.val from rfl, ← map_map, map_nhds_subtype_val,
        hU.nhdsWithin_eq x.2, hΦ hx]
      exact (map_congr (hΦ.eventuallyEq_of_mem (Φ.open_source.mem_nhds hx))).trans
        (Φ.toOpenPartialHomeomorph.map_nhds_eq hx)
    exact h.ge
  refine ⟨.ofContinuousOpenRestrict (hinj.toPartialEquiv f U)
    (fun x hx => (hf x hx).contMDiffAt.continuousAt.continuousWithinAt) ho hU,
    ⟨fun x hx => (hf x hx).contMDiffAt.contMDiffWithinAt,
      contMDiffOn_symm_of_isLocalDiffeomorphAt hf⟩, rfl, rfl⟩

/-- Charts are local diffeomorphisms. -/
theorem IsSmoothChart.isLocalDiffeomorphAt {E H E' H' A B : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [NormedAddCommGroup E']
    [NormedSpace ℝ E'] [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'} [TopologicalSpace A]
    [ChartedSpace H A] [TopologicalSpace B] [ChartedSpace H' B] {f : OpenPartialHomeomorph A B}
    (hf : IsSmoothChart I I' f) {x : A} (hx : x ∈ f.source) : IsLocalDiffeomorphAt I I' ∞ f x :=
  ⟨{ toPartialEquiv := f.toPartialEquiv
     open_source := f.open_source
     open_target := f.open_target
     contMDiffOn_toFun := hf.contMDiffOn
     contMDiffOn_invFun := hf.contMDiffOn_symm }, hx, fun _ _ => rfl⟩

variable {X : Type*} [TopologicalSpace X] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) X]
  [IsManifold (𝓡 3) ∞ X] {o : Manifold.Orientation (𝓡 3) X} {T : ℝ}

/-- The lines of the ellipsoid are local coordinates. -/
theorem Ellipsoid.isLocalDiffeomorphAt_line (E : Ellipsoid o T) (p : ℂ × ℝ) :
    IsLocalDiffeomorphAt (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℝ)) (𝓡 3) ∞ E.line p := by
  refine isLocalDiffeomorphAt_of_bijective_mfderiv (by simp) BoundarylessManifold.isInteriorPoint
    (.of_forall fun _ => E.contMDiff_line.contMDiffAt) ?_
  have e : Module.finrank ℝ (ℂ × ℝ) = Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) := by
    simp [Complex.finrank_real_complex]
  exact ⟨E.injective_mfderiv p, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (f := (mfderiv (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℝ)) (𝓡 3) E.line p).toLinearMap) e).1 (E.injective_mfderiv p)⟩

/-- Two points of lines of the ellipsoid at nearly the same times are equal only if their
coordinates are. -/
theorem Ellipsoid.eq_of_line_eq (E : Ellipsoid o T) {p q : ℂ × ℝ} (h : E.line p = E.line q)
    (hT : |q.2 - p.2| < T) : p = q := by
  obtain ⟨k, rfl⟩ := (E.line_eq_iff p q).1 h
  have h0 : 0 < T := (abs_nonneg _).trans_lt hT
  have hk : k = 0 := by
    by_contra hk
    have h1 : (1 : ℝ) ≤ |(k : ℝ)| := by exact_mod_cast Int.one_le_abs hk
    rw [add_sub_cancel_left, abs_mul, abs_of_pos h0] at hT
    nlinarith
  subst hk
  simp

/-- Two points of lines of the ellipsoid at nearly the same times are equal only if their
coordinates in the box are. -/
theorem Ellipsoid.eq_of_scale_eq (E : Ellipsoid o T) {s : ℝ} (hs : 0 < s) {p q : ℂ × ℝ}
    (h : E.line (1 / 2 + s * p.1, p.2) = E.line (1 / 2 + s * q.1, q.2)) (hT : |q.2 - p.2| < T) :
    p = q := by
  obtain ⟨h1, h2⟩ := Prod.mk.inj (E.eq_of_line_eq h hT)
  exact Prod.ext (mul_left_cancel₀ (by exact_mod_cast hs.ne') (add_left_cancel h1)) h2

/-- The lines of the ellipsoid near the one of `1 / 2` are local coordinates. -/
theorem Ellipsoid.isLocalDiffeomorphAt_scale (E : Ellipsoid o T) {s : ℝ} (hs : 0 < s)
    (p : ℂ × ℝ) : IsLocalDiffeomorphAt 𝓘(ℝ, ℂ × ℝ) (𝓡 3) ∞
      (fun p : ℂ × ℝ => E.line (1 / 2 + s * p.1, p.2)) p := by
  have hs' : (s : ℂ) ≠ 0 := by exact_mod_cast hs.ne'
  let Φ : (ℂ × ℝ) ≃ₘ⟮𝓘(ℝ, ℂ × ℝ), 𝓘(ℝ, ℂ × ℝ)⟯ (ℂ × ℝ) :=
    { toFun := fun p => (1 / 2 + s * p.1, p.2)
      invFun := fun p => ((s : ℂ)⁻¹ * (p.1 - 1 / 2), p.2)
      left_inv := fun p => Prod.ext (by field_simp; ring) rfl
      right_inv := fun p => Prod.ext (by field_simp; ring) rfl
      contMDiff_toFun := ContDiff.contMDiff
        (show ContDiff ℝ ∞ fun p : ℂ × ℝ => ((1 / 2 + s * p.1 : ℂ), p.2) by fun_prop)
      contMDiff_invFun := ContDiff.contMDiff
        (show ContDiff ℝ ∞ fun p : ℂ × ℝ => ((s : ℂ)⁻¹ * (p.1 - 1 / 2), p.2) by fun_prop) }
  have h := E.isLocalDiffeomorphAt_line (Φ p)
  rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod] at h
  exact (Φ.isLocalDiffeomorph p).comp (𝓡 3) X h

/-- The plug lies in the box. -/
theorem Ellipsoid.IsBox.cylinder_subset {E : Ellipsoid o T} {s : ℝ}
    {β : OpenPartialHomeomorph (ℂ × ℝ) X} (hβ : E.IsBox s β) (hs : 0 < s) (hs1 : s < 1 / 8) :
    cylinder 1 0 3 ⊆ β.source := fun p hp => by
  refine hβ.source_eq ▸ ⟨?_, by linarith [hp.2.1], by linarith [hp.2.2]⟩
  refine mem_ball_zero_iff.2 ((mem_closedBall_zero_iff.1 hp.1).trans_lt ?_)
  rw [lt_div_iff₀ (by linarith)]
  linarith

end SeibergWitten.HeegaardPlug
