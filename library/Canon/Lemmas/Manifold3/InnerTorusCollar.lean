/-
The torus of radius 1/2 in the solid torus: compressible, two-sided, with Seifert fibred sides.
-/
import Canon.Manifold3.Incompressible
import Canon.Lemmas.Manifold3.Compressible
import Canon.Lemmas.Manifold3.LoopContractible
import Canon.Lemmas.Manifold3.InnerTorus
import Canon.Lemmas.Manifold3.SeifertProduct
import Canon.Lemmas.Manifold3.ThickenedTorus
import Canon.Lemmas.Manifold3.TwoSidedBasic

/-!
# The compressible torus of the solid torus and its two sides

The torus `innerTorus = {(z, w) | ‖z‖ = 1 / 2}` of the solid torus `D² × S¹` has every property
of a torus of a geometric decomposition except incompressibility.

* `Manifold3.InnerTorus.not_isLoopContractible`: the meridian disc compresses it.
* `Manifold3.InnerTorus.isTwoSided`: it is two-sided, by radial pushing.
* `Manifold3.InnerTorus.isOrientableManifold_outer`,
  `Manifold3.InnerTorus.isOrientableManifold_inner`: the parts of the solid torus outside and
  inside it are orientable 3-manifolds, an open subset of the thickened torus in polar
  coordinates and the product of an open disc with the circle.
* `Manifold3.InnerTorus.nonempty_seifertFibration_piece`: the components of its complement, a
  smaller open solid torus and a half-open thickened torus, are Seifert fibred.
-/

open Set Topology Metric

namespace Manifold3

namespace InnerTorus

/-- The torus of radius `1 / 2` in the solid torus is compressible: the boundary circle of the
meridian disc does not bound in the torus. -/
theorem not_isLoopContractible : ¬ IsLoopContractible innerTorus := by
  intro h
  obtain ⟨g, hg, hgS, hgd⟩ := h meridianDisc isEmbedding_meridianDisc meridianDisc_preimage
  have hmem : ∀ z, g z ∈ innerTorus := fun z => hgS (mem_range_self z)
  refine not_nullhomotopic_meridianLoop
    (ContinuousMap.nullhomotopic_of_extends_closedBall meridianLoop
      ⟨fun z => ⟨g z, hmem z⟩, hg.subtype_mk hmem⟩ fun u => Subtype.ext ?_)
  exact hgd _ (Circle.norm_coe u)

/-- The torus of radius `1 / 2` in the solid torus fails the loop condition: the boundary circle
of the meridian disc bounds no disc in the torus. -/
theorem not_isLoopIncompressible : ¬ IsLoopIncompressible innerTorus := fun h =>
  not_isLoopContractible h.isLoopContractible

/-- The torus of radius `1 / 2` is closed in the solid torus. -/
theorem isClosed_innerTorus : IsClosed innerTorus :=
  isClosed_eq (continuous_norm.comp (continuous_subtype_val.comp continuous_fst)) continuous_const

/-- Polar coordinates on the part of the closed unit disc outside the circle of radius `1 / 2`:
the point `z` goes to `(z / ‖z‖, ‖z‖)` in the annulus `S¹ × [0, 1]`, and the image is the part
of the annulus over `(1 / 2, 1]`. -/
noncomputable def outerDiscHomeomorph :
    {z : closedBall (0 : ℂ) 1 | 1 / 2 < ‖(z : ℂ)‖} ≃ₜ
      {q : Circle × Icc (0 : ℝ) 1 | 1 / 2 < (q.2 : ℝ)} where
  toFun z := ⟨(⟨(z.1 : ℂ) / ‖(z.1 : ℂ)‖, mem_sphere_zero_iff_norm.2 (by
      have hz : (1 : ℝ) / 2 < ‖(z.1 : ℂ)‖ := z.2
      have h : ‖(z.1 : ℂ)‖ ≠ 0 := by linarith
      rw [norm_div, Complex.norm_real, norm_norm, div_self h])⟩,
    ⟨‖(z.1 : ℂ)‖, norm_nonneg _, mem_closedBall_zero_iff.1 z.1.2⟩), z.2⟩
  invFun q := ⟨⟨((q.1.2 : ℝ) : ℂ) * (q.1.1 : ℂ), by
      rw [mem_closedBall_zero_iff, norm_mul, Complex.norm_real, Circle.norm_coe, mul_one,
        Real.norm_of_nonneg q.1.2.2.1]
      exact q.1.2.2.2⟩, by
      change 1 / 2 < ‖((q.1.2 : ℝ) : ℂ) * (q.1.1 : ℂ)‖
      rw [norm_mul, Complex.norm_real, Circle.norm_coe, mul_one, Real.norm_of_nonneg q.1.2.2.1]
      exact q.2⟩
  left_inv z := by
    have hz : (1 : ℝ) / 2 < ‖(z.1 : ℂ)‖ := z.2
    have hne : ((‖(z.1 : ℂ)‖ : ℝ) : ℂ) ≠ 0 := by
      have h : ‖(z.1 : ℂ)‖ ≠ 0 := by linarith
      exact_mod_cast h
    refine Subtype.ext (Subtype.ext ?_)
    change ((‖(z.1 : ℂ)‖ : ℝ) : ℂ) * ((z.1 : ℂ) / ((‖(z.1 : ℂ)‖ : ℝ) : ℂ)) = (z.1 : ℂ)
    field_simp
  right_inv q := by
    have hq : (1 : ℝ) / 2 < (q.1.2 : ℝ) := q.2
    have hne : (((q.1.2 : ℝ)) : ℂ) ≠ 0 := by
      have h : (q.1.2 : ℝ) ≠ 0 := by linarith
      exact_mod_cast h
    have hn : ‖((q.1.2 : ℝ) : ℂ) * (q.1.1 : ℂ)‖ = (q.1.2 : ℝ) := by
      rw [norm_mul, Complex.norm_real, Circle.norm_coe, mul_one, Real.norm_of_nonneg q.1.2.2.1]
    refine Subtype.ext (Prod.ext (Circle.ext ?_) (Subtype.ext hn))
    change ((q.1.2 : ℝ) : ℂ) * (q.1.1 : ℂ) / ((‖((q.1.2 : ℝ) : ℂ) * (q.1.1 : ℂ)‖ : ℝ) : ℂ) =
      (q.1.1 : ℂ)
    rw [hn]
    field_simp
  continuous_toFun := by
    have h1 : Continuous fun z : {z : closedBall (0 : ℂ) 1 | 1 / 2 < ‖(z : ℂ)‖} => (z.1 : ℂ) :=
      continuous_subtype_val.comp continuous_subtype_val
    refine Continuous.subtype_mk (Continuous.prodMk ?_ ?_) _
    · refine Circle.isEmbedding_coe.continuous_iff.2 ?_
      refine h1.div (Complex.continuous_ofReal.comp (continuous_norm.comp h1)) fun z => ?_
      have hz : (1 : ℝ) / 2 < ‖(z.1 : ℂ)‖ := z.2
      have h : ‖(z.1 : ℂ)‖ ≠ 0 := by linarith
      exact_mod_cast h
    · exact Continuous.subtype_mk (continuous_norm.comp h1) _
  continuous_invFun := by
    refine Continuous.subtype_mk (Continuous.subtype_mk ?_ _) _
    exact (Complex.continuous_ofReal.comp (continuous_subtype_val.comp
      (continuous_snd.comp continuous_subtype_val))).mul
      (Circle.isEmbedding_coe.continuous.comp (continuous_fst.comp continuous_subtype_val))

/-- The part of the solid torus outside the torus of radius `1 / 2` is an orientable 3-manifold:
in polar coordinates it is an open subset of the thickened torus. -/
theorem isOrientableManifold_outer :
    IsOrientableManifold ↥{p : closedBall (0 : ℂ) 1 × Circle | 1 / 2 < ‖(p.1 : ℂ)‖} := by
  have hV : IsOpen {q : Circle × Icc (0 : ℝ) 1 | 1 / 2 < (q.2 : ℝ)} :=
    isOpen_lt continuous_const (continuous_subtype_val.comp continuous_snd)
  exact (ThickenedTorus.isOrientableManifold.prod_circle_of_isOpen hV).of_homeomorph
    ((outerDiscHomeomorph.symm.prodCongr (Homeomorph.refl Circle)).trans
      (preimageFstProdHomeomorph {z : closedBall (0 : ℂ) 1 | 1 / 2 < ‖(z : ℂ)‖}))

/-- The torus of radius `1 / 2` is two-sided in the solid torus, whose boundary is the torus of
radius `1`: the point `(z, w)` is pushed to `((1 + s / 2) z, w)`, for `s ∈ [-1, 1]`, and the
image, the thickened torus between the radii `1 / 4` and `3 / 4`, is a neighbourhood of the torus
that misses the boundary. -/
theorem isTwoSidedRel :
    IsTwoSidedRel {p : closedBall (0 : ℂ) 1 × Circle | ‖(p.1 : ℂ)‖ = 1} innerTorus := by
  have hcomp : CompactSpace innerTorus :=
    isCompact_iff_compactSpace.mp isClosed_innerTorus.isCompact
  have hnorm : ∀ q : innerTorus × Icc (-1 : ℝ) 1,
      ‖((1 + (q.2 : ℝ) / 2 : ℝ) : ℂ) * (q.1.1.1 : ℂ)‖ = (1 + (q.2 : ℝ) / 2) / 2 := by
    intro q
    have h1 : ‖(q.1.1.1 : ℂ)‖ = 1 / 2 := q.1.2
    have h2 : (0 : ℝ) ≤ 1 + (q.2 : ℝ) / 2 := by linarith [q.2.2.1]
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg h2, h1]
    ring
  have hmem : ∀ q : innerTorus × Icc (-1 : ℝ) 1,
      ((1 + (q.2 : ℝ) / 2 : ℝ) : ℂ) * (q.1.1.1 : ℂ) ∈ closedBall (0 : ℂ) 1 := by
    intro q
    rw [mem_closedBall_zero_iff, hnorm q]
    linarith [q.2.2.2]
  refine isTwoSidedRel_of_isEmbedding
    (h := fun q => (⟨((1 + (q.2 : ℝ) / 2 : ℝ) : ℂ) * (q.1.1.1 : ℂ), hmem q⟩, q.1.1.2))
    ?_ ?_ ?_ ?_
  · refine (Continuous.isClosedEmbedding ?_ ?_).isEmbedding
    · refine Continuous.prodMk (Continuous.subtype_mk ?_ _)
        (continuous_snd.comp (continuous_subtype_val.comp continuous_fst))
      have h1 : Continuous fun q : innerTorus × Icc (-1 : ℝ) 1 => (q.1.1.1 : ℂ) :=
        continuous_subtype_val.comp (continuous_fst.comp (continuous_subtype_val.comp
          continuous_fst))
      have h2 : Continuous fun q : innerTorus × Icc (-1 : ℝ) 1 => (q.2 : ℝ) :=
        continuous_subtype_val.comp continuous_snd
      exact (Complex.continuous_ofReal.comp (continuous_const.add (h2.div_const 2))).mul h1
    · intro q q' hq
      have h1 : ((1 + (q.2 : ℝ) / 2 : ℝ) : ℂ) * (q.1.1.1 : ℂ) =
          ((1 + (q'.2 : ℝ) / 2 : ℝ) : ℂ) * (q'.1.1.1 : ℂ) :=
        congrArg (fun x : closedBall (0 : ℂ) 1 × Circle => (x.1 : ℂ)) hq
      have h2 : q.1.1.2 = q'.1.1.2 := (Prod.ext_iff.mp hq).2
      have h3 : (q.2 : ℝ) = q'.2 := by
        have h4 := congrArg norm h1
        rw [hnorm q, hnorm q'] at h4
        linarith
      have h5 : (q.1.1.1 : ℂ) = q'.1.1.1 := by
        rw [h3] at h1
        have h6 : ((1 + (q'.2 : ℝ) / 2 : ℝ) : ℂ) ≠ 0 := by
          rw [Ne, Complex.ofReal_eq_zero]
          linarith [q'.2.2.1]
        exact mul_left_cancel₀ h6 h1
      exact Prod.ext (Subtype.ext (Prod.ext (Subtype.ext h5) h2)) (Subtype.ext h3)
  · intro p s hs
    refine Prod.ext (Subtype.ext ?_) rfl
    change ((1 + (s : ℝ) / 2 : ℝ) : ℂ) * (p.1.1 : ℂ) = p.1.1
    rw [hs]
    simp
  · have hopen : IsOpen {p : closedBall (0 : ℂ) 1 × Circle |
        1 / 4 < ‖(p.1 : ℂ)‖ ∧ ‖(p.1 : ℂ)‖ < 3 / 4} := by
      have h1 : Continuous fun p : closedBall (0 : ℂ) 1 × Circle => ‖(p.1 : ℂ)‖ :=
        continuous_norm.comp (continuous_subtype_val.comp continuous_fst)
      exact (isOpen_lt continuous_const h1).inter (isOpen_lt h1 continuous_const)
    refine Filter.mem_of_superset (hopen.mem_nhdsSet.mpr ?_) ?_
    · intro p hp
      have hp' : ‖(p.1 : ℂ)‖ = 1 / 2 := hp
      change 1 / 4 < ‖(p.1 : ℂ)‖ ∧ ‖(p.1 : ℂ)‖ < 3 / 4
      rw [hp']
      norm_num
    · rintro ⟨z, w⟩ ⟨h1, h2⟩
      have h1' : 1 / 4 < ‖(z : ℂ)‖ := h1
      have h2' : ‖(z : ℂ)‖ < 3 / 4 := h2
      have hr : (0 : ℝ) < 2 * ‖(z : ℂ)‖ := by linarith
      have hx : ‖(z : ℂ) / ((2 * ‖(z : ℂ)‖ : ℝ) : ℂ)‖ = 1 / 2 := by
        rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hr.le]
        field_simp
      have hx' : (z : ℂ) / ((2 * ‖(z : ℂ)‖ : ℝ) : ℂ) ∈ closedBall (0 : ℂ) 1 := by
        rw [mem_closedBall_zero_iff, hx]
        norm_num
      refine ⟨(⟨(⟨_, hx'⟩, w), hx⟩, ⟨4 * ‖(z : ℂ)‖ - 2, by linarith, by linarith⟩), ?_⟩
      refine Prod.ext (Subtype.ext ?_) rfl
      change ((1 + (4 * ‖(z : ℂ)‖ - 2) / 2 : ℝ) : ℂ) * ((z : ℂ) / ((2 * ‖(z : ℂ)‖ : ℝ) : ℂ)) = z
      have h3 : (1 + (4 * ‖(z : ℂ)‖ - 2) / 2 : ℝ) = 2 * ‖(z : ℂ)‖ := by ring
      rw [h3]
      have h4 : ((2 * ‖(z : ℂ)‖ : ℝ) : ℂ) ≠ 0 := by
        rw [Ne, Complex.ofReal_eq_zero]
        exact hr.ne'
      exact mul_div_cancel₀ _ h4
  · intro x t
    have h1 : ‖(x.1.1 : ℂ)‖ = 1 / 2 := x.2
    have h2 := hnorm (x, t)
    constructor
    · intro h3
      have h4 : ‖((1 + (t : ℝ) / 2 : ℝ) : ℂ) * (x.1.1 : ℂ)‖ = 1 := h3
      rw [h2] at h4
      linarith [t.2.2]
    · intro h3
      have h4 : ‖(x.1.1 : ℂ)‖ = 1 := h3
      rw [h1] at h4
      norm_num at h4

/-- The torus of radius `1 / 2` is two-sided in the solid torus. -/
theorem isTwoSided : IsTwoSided innerTorus :=
  isTwoSidedRel.isTwoSided TopManifold.boundary_solidTorus

/-- The part of the solid torus inside the torus of radius `1 / 2` is an orientable 3-manifold:
the product of an open disc with the circle. -/
theorem isOrientableManifold_inner :
    IsOrientableManifold ↥{p : closedBall (0 : ℂ) 1 × Circle | ‖(p.1 : ℂ)‖ < 1 / 2} := by
  have hU : IsOpen {w : ℂ | ‖w‖ < 1 / 2} := isOpen_lt continuous_norm continuous_const
  have hsub : {w : ℂ | ‖w‖ < 1 / 2} ⊆ closedBall 0 1 := fun w hw => by
    have hw' : ‖w‖ < 1 / 2 := hw
    exact mem_closedBall_zero_iff.2 (by linarith)
  exact (isOrientableManifold_prod_circle_of_isOpen hU).of_homeomorph
    (((subsetClosedBallHomeomorph hsub).symm.prodCongr (Homeomorph.refl Circle)).trans
      (preimageFstProdHomeomorph {z : closedBall (0 : ℂ) 1 | ‖(z : ℂ)‖ < 1 / 2}))

/-- The components of the complement of the torus of radius `1 / 2` in the solid torus are
Seifert fibred: each lies inside the torus, in the product of an open disc with the circle, or
outside it, in a half-open thickened torus. -/
theorem nonempty_seifertFibration_piece (p : closedBall (0 : ℂ) 1 × Circle) :
    Nonempty (SeifertFibration (connectedComponentIn innerTorusᶜ p)) := by
  have hW : IsOpen {z : closedBall (0 : ℂ) 1 | ‖(z : ℂ)‖ = 1 / 2}ᶜ :=
    (isClosed_eq (continuous_norm.comp continuous_subtype_val) continuous_const).isOpen_compl
  have hcompl : innerTorusᶜ = Prod.fst ⁻¹' {z : closedBall (0 : ℂ) 1 | ‖(z : ℂ)‖ = 1 / 2}ᶜ := rfl
  have hnorm : Continuous fun q : closedBall (0 : ℂ) 1 × Circle => ‖(q.1 : ℂ)‖ :=
    continuous_norm.comp (continuous_subtype_val.comp continuous_fst)
  have hopen : IsOpen (connectedComponentIn innerTorusᶜ p) := by
    have := hasDiscNhds_closedBall.locallyConnectedSpace
    rw [hcompl, connectedComponentIn_preimage_fst]
    exact hW.connectedComponentIn.preimage continuous_fst
  have hsub : connectedComponentIn innerTorusᶜ p ⊆
      {q : closedBall (0 : ℂ) 1 × Circle | ‖(q.1 : ℂ)‖ < 1 / 2} ∪
        {q : closedBall (0 : ℂ) 1 × Circle | 1 / 2 < ‖(q.1 : ℂ)‖} := fun q hq =>
    lt_or_gt_of_ne (connectedComponentIn_subset _ _ hq)
  have hdisj : Disjoint {q : closedBall (0 : ℂ) 1 × Circle | ‖(q.1 : ℂ)‖ < 1 / 2}
      {q : closedBall (0 : ℂ) 1 × Circle | 1 / 2 < ‖(q.1 : ℂ)‖} :=
    Set.disjoint_left.2 fun q (h₁ : ‖(q.1 : ℂ)‖ < 1 / 2) (h₂ : 1 / 2 < ‖(q.1 : ℂ)‖) =>
      lt_asymm h₁ h₂
  have hM : IsOrientableManifold (connectedComponentIn innerTorusᶜ p) := by
    rcases isPreconnected_connectedComponentIn.subset_or_subset (isOpen_lt hnorm continuous_const)
      (isOpen_lt continuous_const hnorm) hdisj hsub with h | h
    · exact isOrientableManifold_inner.of_isOpen_of_subset hopen h
    · exact isOrientableManifold_outer.of_isOpen_of_subset hopen h
  rw [hcompl] at hM ⊢
  exact nonempty_seifertFibration_connectedComponentIn_preimage_fst' hasDiscNhds_closedBall hW p hM

end InnerTorus

end Manifold3
