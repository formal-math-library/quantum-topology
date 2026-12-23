/-
Fibred solid tori in a Seifert manifold put together from a circle bundle and solid tori.
-/
import Canon.Lemmas.Links3.Seifert.OrbitFibration
import Canon.Lemmas.Links3.Seifert.PresentationAction
import Canon.Lemmas.Links3.Seifert.TubeSign

/-!
# Fibred solid tori of a presentation

The solid tori of a presentation of a Seifert manifold, with a collar in the circle bundle, and the
solid tori over discs of the base are fibred solid tori of the circle action.

## Main results

* `Published3.SeifertPresentation.exists_thickTube`: the solid tori with their collars.
* `Published3.SeifertPresentation.exists_isLinearTube`: every point lies inside a solid torus on
  which the action is linear, if no `β_i` is `0`.
* `Published3.SeifertPresentation.exists_fibres_eq_orbitRel`: then the orbits are the fibres of a
  Seifert fibration.
-/

open Metric Set Topology Manifold3
open scoped Manifold

namespace Published3.SeifertPresentation

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) 1 M] {o : Manifold.Orientation (𝓡 3) M} {n : ℕ} {α β : Fin (n + 2) → ℤ}
  (P : SeifertPresentation o α β)

/-- The `i`-th solid torus and a collar of its boundary in the circle bundle make one embedded solid
torus. -/
theorem exists_thickTube (i : Fin (n + 2)) :
    ∃ e : closedBall (0 : ℂ) 1 × Circle → M, IsClosedEmbedding e ∧
      (∀ x, e (innerTorus x) = P.tube i x) ∧
      ∀ (u w : Circle) (t : unitInterval) (h : _ ∈ holedAnnulus n), e (outerTorus ((u, w), t)) =
        P.bundle (⟨collarCircle n i (1 + t / 4) (u ^ β i * w ^ P.b i), h⟩, u ^ α i * w ^ P.a i) :=
  have := P.t2Space
  exists_solidTorus_of_linear P.isDehnFillingGluing.1 (P.isDehnFillingGluing.2.1 i)
    (P.det_eq_one i ▸ isUnit_one) (P.tube_boundary i)
    fun x => (P.tube_mem_range_bundle_iff i x).1

/-- Every point lies inside an embedded solid torus on which the circle acts linearly, if no `β_i`
is `0`. -/
theorem exists_isLinearTube (hβ : ∀ i, β i ≠ 0) (x : M) :
    letI := P.circleAction
    ∃ (e : closedBall (0 : ℂ) 1 × Circle → M) (p q : ℤ) (y : closedBall (0 : ℂ) 1 × Circle),
      IsLinearTube e p q ∧ ‖(y.1 : ℂ)‖ < 1 ∧ e y = x := by
  let := P.circleAction
  have htube : ∀ i y, ∃ (e : closedBall (0 : ℂ) 1 × Circle → M) (p q : ℤ)
      (z : closedBall (0 : ℂ) 1 × Circle),
      IsLinearTube e p q ∧ ‖(z.1 : ℂ)‖ < 1 ∧ e z = P.tube i y := fun i y => by
    obtain ⟨e, he, hin, hout⟩ := P.exists_thickTube i
    refine ⟨e, P.b i, -β i, innerTorus y, ⟨he, ⟨α i, P.a i, by linarith [P.det_eq_one i]⟩,
      neg_ne_zero.2 (hβ i), fun θ z w => ?_⟩, ?_, hin y⟩
    · have hcov : (z, w) ∈ range innerTorus ∪ range outerTorus :=
        isGluedAlong_innerTorus_outerTorus.cover ▸ mem_univ _
      rcases hcov with ⟨⟨v, w⟩, h⟩ | ⟨⟨⟨u, v⟩, t⟩, h⟩ <;> obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 h
      · refine (congrArg (θ • ·) (hin (v, w))).trans ((P.circleAction_tube θ i v w).trans
          ((hin _).symm.trans (congrArg e (Prod.ext (Subtype.ext ?_) rfl))))
        exact mul_left_comm _ _ _
      · have hm := collarCircle_mem (n := n) i (s := 1 + t / 4)
          ⟨by linarith [t.2.1], by linarith [t.2.2]⟩
        obtain ⟨h2, h3⟩ := P.zpow_mul_zpow_rotate θ u v i
        have h4 := hout (θ ^ P.b i * u) (θ ^ (-β i) * v) t (hm _)
        simp only [h2, h3] at h4
        refine (congrArg (θ • ·) (hout u v t (hm _))).trans ((P.circleAction_bundle θ _ _).trans
          (h4.symm.trans (congrArg e (Prod.ext (Subtype.ext ?_) rfl))))
        exact mul_left_comm _ _ _
    · have h1 := mem_closedBall_zero_iff.1 y.1.2
      show ‖((4 / 5 : ℝ) : ℂ) * y.1‖ < 1
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by norm_num)]
      linarith
  rcases P.exists_eq x with ⟨⟨z, s⟩, rfl⟩ | ⟨i, y, rfl⟩
  · by_cases hz : (z : ℂ) ∈ interior (holedAnnulus n)
    · obtain ⟨r, hr, hball⟩ := nhds_basis_closedBall.mem_iff.1 (mem_interior_iff_mem_nhds.1 hz)
      have hm : ∀ y : closedBall (0 : ℂ) 1, (z : ℂ) + r * y ∈ holedAnnulus n := fun y => hball (by
        have h1 := mem_closedBall_zero_iff.1 y.2
        rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_mul, Complex.norm_real,
          Real.norm_of_nonneg hr.le]
        nlinarith)
      have := P.t2Space
      refine ⟨fun y => P.bundle (⟨z + r * y.1, hm y.1⟩, y.2), 0, 1, (0, s),
        ⟨Continuous.isClosedEmbedding (P.isDehnFillingGluing.1.continuous.comp (by fun_prop))
          fun y y' h => ?_, isCoprime_one_right, one_ne_zero, fun θ y w => ?_⟩, ?_, ?_⟩
      · obtain ⟨h1, h2⟩ := Prod.ext_iff.1 (P.bundle_injective h)
        exact Prod.ext (Subtype.ext (mul_left_cancel₀ (Complex.ofReal_ne_zero.2 hr.ne')
          (add_left_cancel (congrArg Subtype.val h1)))) h2
      · refine (P.circleAction_bundle θ _ w).trans
          (congrArg P.bundle (Prod.ext (Subtype.ext ?_) ?_))
        · show (z : ℂ) + r * y = z + r * (((θ ^ (0 : ℤ) : Circle) : ℂ) * y)
          rw [zpow_zero, Circle.coe_one, one_mul]
        · exact congrArg (· * w) (zpow_one θ).symm
      · show ‖((0 : closedBall (0 : ℂ) 1) : ℂ)‖ < 1
        simp
      · refine congrArg P.bundle (Prod.ext (Subtype.ext ?_) rfl)
        show (z : ℂ) + r * ((0 : closedBall (0 : ℂ) 1) : ℂ) = z
        simp
    · obtain ⟨i, u, hu⟩ := exists_boundaryCircle_of_notMem_interior z.2 hz
      have h1 : P.bundle (z, s) ∈ P.bundle '' boundaryTorus n i :=
        mem_image_of_mem _ ⟨u, Subtype.ext hu⟩
      rw [← P.isDehnFillingGluing.2.2.2.2.2.1 i] at h1
      obtain ⟨y, -, hy⟩ := h1
      exact hy ▸ htube i y
  · exact htube i y

/-- The orbits of the circle action are the fibres of a Seifert fibration, if no `β_i` is `0`. -/
theorem exists_fibres_eq_orbitRel (hβ : ∀ i, β i ≠ 0) :
    letI := P.circleAction
    ∃ S : SeifertFibration M, S.fibres = MulAction.orbitRel Circle M := by
  let := P.circleAction
  have := P.t2Space
  have := P.compactSpace
  have := ChartedSpace.secondCountable_of_sigmaCompact (EuclideanSpace ℝ (Fin 3)) M
  refine ⟨SeifertFibration.ofLocalModels (isOrientableManifold_of_orientation o)
    (MulAction.orbitRel Circle M) fun x => ?_, rfl⟩
  obtain ⟨e, p, q, y, he, hy, rfl⟩ := P.exists_isLinearTube hβ x
  exact he.exists_nhds hy

end Published3.SeifertPresentation
