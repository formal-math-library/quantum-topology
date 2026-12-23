import Canon.Geometry.SkeinCount.Curve
import Canon.Lemmas.SkeinCount.DiscModel

/-!
# Maps of the disc as curves

* `StatementNotions.BareHolomorphicCurve.disc`: the curve given by a map of the closed disc.
* `StatementNotions.BareHolomorphicCurve.mfderiv_disc`: its derivative.
* `StatementNotions.BareHolomorphicCurve.isBare_disc_iff`: it is bare unless it is constant.
* `StatementNotions.BareHolomorphicCurve.bulge`: a map of the disc that is holomorphic along the
  boundary alone.
-/

noncomputable section

namespace StatementNotions.BareHolomorphicCurve

open Set Metric SkeinsOnBranes Canon.Models.CayleyDisc
open scoped Manifold ContDiff

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {X : Type} [TopologicalSpace X]
  [ChartedSpace E X]

/-- Multiplication by `i` on the tangent spaces of the plane. -/
def mulI : ∀ x : ℂ, TangentSpace 𝓘(ℝ, ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, ℂ) x :=
  fun _ => (ContinuousLinearMap.mul ℝ ℂ Complex.I : ℂ →L[ℝ] ℂ)

/-- The curve given by a map of the closed disc. -/
def disc (f : ℂ → X) (hf : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, E) ∞ f (closedBall 0 1)) : NodalMap E X where
  carrier := Surface
  orientation := Disc.orientation
  orientation_eq _ := rfl
  toFun p := f (val p)
  contMDiff_toFun := hf.comp_contMDiff Disc.contMDiff_val
    fun p => mem_closedBall_zero_iff.2 (norm_val_le p)
  nodes := ∅
  isNodeSet := isNodeSet_empty _

/-- The derivative of a map of the disc. -/
theorem mfderiv_disc {f : ℂ → X} (hf : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, E) ∞ f (closedBall 0 1))
    (p : Surface) (v : EuclideanSpace ℝ (Fin 2)) :
    mfderiv (𝓡∂ 2) 𝓘(ℝ, E) (disc f hf).toFun p v =
      mfderivWithin 𝓘(ℝ, ℂ) 𝓘(ℝ, E) f (closedBall 0 1) (val p)
        (Disc.scale (Disc.index p) (val p) * Disc.planeEquiv v) := by
  rw [← Disc.mfderiv_val]
  have h := ((hf.mdifferentiableOn (by norm_num)) (val p)
    (mem_closedBall_zero_iff.2 (norm_val_le p))).hasMFDerivWithinAt.comp p
    ((Disc.contMDiff_val.mdifferentiable (by norm_num)) p).hasMFDerivAt.hasMFDerivWithinAt
    (s := univ) fun q _ => mem_closedBall_zero_iff.2 (norm_val_le q)
  exact DFunLike.congr_fun (hasMFDerivWithinAt_univ.1 h).mfderiv v

/-- The scale of the charts of the disc has no zeros. -/
theorem scale_ne_zero (p : Surface) : Disc.scale (Disc.index p) (val p) ≠ 0 :=
  div_ne_zero (mul_ne_zero (neg_ne_zero.2 Complex.I_ne_zero)
    (pow_ne_zero 2 (sub_ne_zero.2 (Disc.val_ne_centre p).symm)))
    (mul_ne_zero two_ne_zero (centre_ne_zero _))

/-- The derivatives of a map of the disc to the plane along the coordinates. -/
theorem partialDeriv_disc {f : ℂ → ℂ} (hf : ContDiff ℝ ∞ f) (p : Surface) :
    (disc f hf.contMDiff.contMDiffOn).partialDeriv p 0 =
        fderiv ℝ f (val p) (Disc.scale (Disc.index p) (val p) * Complex.I) ∧
      (disc f hf.contMDiff.contMDiffOn).partialDeriv p 1 =
        fderiv ℝ f (val p) (Disc.scale (Disc.index p) (val p)) := by
  have h (v : EuclideanSpace ℝ (Fin 2)) :
      mfderiv (𝓡∂ 2) 𝓘(ℝ, ℂ) (disc f hf.contMDiff.contMDiffOn).toFun p v =
        fderiv ℝ f (val p) (Disc.scale (Disc.index p) (val p) * Disc.planeEquiv v) := by
    rw [mfderiv_disc, mfderivWithin_eq_fderivWithin, fderivWithin_eq_fderiv
      (uniqueDiffOn_convex (convex_closedBall _ _) (by simp [interior_closedBall]) _
        (mem_closedBall_zero_iff.2 (norm_val_le p))) (hf.differentiable (by simp) _)]
    rfl
  exact ⟨(h _).trans (by rw [Disc.planeEquiv_single_zero]),
    (h _).trans (by rw [Disc.planeEquiv_single_one, mul_one])⟩

/-- For a map of the disc to the plane with derivative `a v + b v̄` at a point, the equation for
multiplication by `i` says there that `b = 0`. -/
theorem partialDeriv_disc_iff {f : ℂ → ℂ} (hf : ContDiff ℝ ∞ f) {p : Surface} {a b : ℂ}
    (h : ∀ v, fderiv ℝ f (val p) v = a * v + b * (starRingEnd ℂ) v) :
    (disc f hf.contMDiff.contMDiffOn).partialDeriv p 0 =
      Complex.I * (disc f hf.contMDiff.contMDiffOn).partialDeriv p 1 ↔ b = 0 := by
  obtain ⟨h0, h1⟩ := partialDeriv_disc hf p
  have hs := scale_ne_zero p
  have hI := Complex.I_ne_zero
  rw [h0, h1, h, h, map_mul, Complex.conj_I]
  constructor
  · intro h2
    have h3 : b * (starRingEnd ℂ) (Disc.scale (Disc.index p) (val p)) * (2 * Complex.I) = 0 := by
      linear_combination -h2
    simpa [hs] using h3
  · rintro rfl
    ring

/-- The identity of the disc, changed inside and to first order not at all along the circle. -/
def bulge (z : ℂ) : ℂ := z + (1 - z * (starRingEnd ℂ) z) ^ 2

theorem contDiff_bulge : ContDiff ℝ ∞ bulge :=
  contDiff_id.add ((contDiff_const.sub (contDiff_id.mul Complex.conjCLE.contDiff)).pow 2)

theorem fderiv_bulge (z v : ℂ) : fderiv ℝ bulge z v =
    (1 - 2 * (1 - z * (starRingEnd ℂ) z) * (starRingEnd ℂ) z) * v +
      -(2 * (1 - z * (starRingEnd ℂ) z) * z) * (starRingEnd ℂ) v := by
  have h := (hasFDerivAt_id (𝕜 := ℝ) z).add ((((hasFDerivAt_id (𝕜 := ℝ) z).mul
    (Complex.conjCLE.hasFDerivAt (x := z))).const_sub 1).pow 2)
  refine (DFunLike.congr_fun h.fderiv v).trans ?_
  simp
  ring

/-- A curve with connected domain is bare unless it is constant. -/
theorem isBare_of_ne {u : NodalMap E X} [PreconnectedSpace u.carrier] {p q : u.carrier}
    (h : u.toFun p ≠ u.toFun q) : u.IsBare := fun x => by
  have hc := PreconnectedSpace.connectedComponent_eq_univ x
  by_cases hx : u.toFun p = u.toFun x
  · exact ⟨q, hc ▸ mem_univ _, fun h' => h (hx.trans h'.symm)⟩
  · exact ⟨p, hc ▸ mem_univ _, hx⟩

variable {f : ℂ → X} (hf : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, E) ∞ f (closedBall 0 1))

/-- The boundary of the disc is the unit circle. -/
theorem mapsTo_boundary_disc_iff {L : Set X} :
    MapsTo (disc f hf).toFun ((𝓡∂ 2).boundary (disc f hf).carrier) L ↔ MapsTo f (sphere 0 1) L :=
  ⟨fun h z hz => h ((mem_boundary_iff (⟨z, sphere_subset_closedBall hz⟩ : Surface)).2
    (mem_sphere_zero_iff_norm.1 hz)),
    fun h p hp => h (mem_sphere_zero_iff_norm.2 ((mem_boundary_iff p).1 hp))⟩

/-- A map of the disc is bare unless it is constant. -/
theorem isBare_disc_iff : (disc f hf).IsBare ↔ ∃ z ∈ closedBall (0 : ℂ) 1, f z ≠ f 0 := by
  have : PreconnectedSpace (disc f hf).carrier := inferInstanceAs (PreconnectedSpace Surface)
  refine ⟨fun h => ?_, fun ⟨z, hz, hne⟩ => isBare_of_ne (p := ⟨z, hz⟩) (q := Disc.middle) hne⟩
  obtain ⟨q, -, hq⟩ := h Disc.middle
  exact ⟨val q, mem_closedBall_zero_iff.2 (norm_val_le q), hq⟩

end StatementNotions.BareHolomorphicCurve
