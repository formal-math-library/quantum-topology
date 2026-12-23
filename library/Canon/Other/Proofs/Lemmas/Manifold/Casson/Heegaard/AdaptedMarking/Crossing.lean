import Canon.Other.Proofs.Lemmas.Manifold.Casson.GenusOneMarking
import Canon.Other.Proofs.Lemmas.Manifold.Casson.Heegaard.AdaptedMarking.TorusDisc
import Canon.Other.Proofs.Lemmas.Manifold.Casson.Heegaard.Collar

/-!
# The crossing at the corner of a thickened torus

About the point opposite the puncture a thickened torus is a positive chart in which the two
circles through that point are axes and the splitting surface is the horizontal plane.

## Main results

* `Canon.CassonHeegaard.IsThickSurface.exists_crossingChart`
-/

noncomputable section

open Set Filter Topology Module Function
open scoped Manifold ContDiff

namespace Canon.CassonHeegaard

/-- The angles about the point opposite the puncture. -/
def cornerAngles (v : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  GenusOne.squash v + !₂[Real.pi, Real.pi, 0]

/-- A corner angle is within one of a half turn. -/
theorem abs_arctan_div_four_lt (t : ℝ) : |Real.arctan t / 4| < 1 :=
  abs_lt.2 ⟨by linarith [Real.neg_pi_div_two_lt_arctan t, Real.pi_lt_four],
    by linarith [Real.arctan_lt_pi_div_two t, Real.pi_lt_four]⟩

/-- The corner chart stays off the puncture. -/
theorem cornerAngles_mem (v : EuclideanSpace ℝ (Fin 3)) :
    thickCoord (cornerAngles v) ∈ thickDomain := by
  rintro ⟨w, hw, e⟩
  have h1 : |w.1| ≤ 1 := abs_le_one_iff_mul_self_le_one.2 (by nlinarith [hw.out])
  obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 (Prod.ext_iff.1 e).1
  have ha := abs_lt.1 (abs_arctan_div_four_lt (v 0))
  have hb := abs_le.1 h1
  simp [cornerAngles, GenusOne.squash] at hm
  have hπ := Real.pi_gt_three
  have h3 : (-1 : ℝ) < m ∧ (m : ℝ) < 0 := by constructor <;> nlinarith
  have : -1 < m ∧ m < 0 := by exact_mod_cast h3
  omega

/-- The differential of the corner angles is positive. -/
theorem det_fderiv_cornerAngles_pos (v : EuclideanSpace ℝ (Fin 3)) :
    0 < LinearMap.det (fderiv ℝ cornerAngles v).toLinearMap := by
  rw [show fderiv ℝ cornerAngles v = fderiv ℝ GenusOne.squash v from fderiv_add_const _]
  exact GenusOne.det_fderiv_squash_pos v

/-- The corner angles are smooth. -/
theorem contDiff_cornerAngles : ContDiff ℝ ∞ cornerAngles :=
  GenusOne.contDiff_squash.add contDiff_const

/-- Distinct parameters of the corner give distinct points. -/
theorem injective_thickCoord_cornerAngles : Injective (thickCoord ∘ cornerAngles) := by
  intro v w h
  have key : ∀ a b : ℝ, Circle.exp (Real.arctan a / 4) = Circle.exp (Real.arctan b / 4) →
      a = b := fun a b h => by
    have ha := abs_lt.1 (abs_arctan_div_four_lt a)
    have hb := abs_lt.1 (abs_arctan_div_four_lt b)
    obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 h
    have hπ := Real.pi_gt_three
    have h3 : (-1 : ℝ) < m ∧ (m : ℝ) < 1 := by constructor <;> nlinarith
    have : -1 < m ∧ m < 1 := by exact_mod_cast h3
    obtain rfl : m = 0 := by omega
    exact Real.arctan_injective (by simpa using hm)
  simp [thickCoord, cornerAngles, GenusOne.squash] at h
  obtain ⟨⟨h0, h1⟩, h2⟩ := h
  ext i
  fin_cases i
  exacts [key _ _ h0, key _ _ h1, h2]

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : ManifoldOrientation (𝓡 3) M} {K : Set M}
  {e : (Circle × Circle) × ℝ → M} {U V : Set M}

/-- A thickened surface along which a splitting runs has a positive chart at the corner in which
the splitting is horizontal and the two circles of the torus are axes. -/
theorem IsThickSurface.exists_crossingChart (he : IsThickSurface o K e)
    (hs : SplitsAlong U V e) :
    ∃ φ : EuclideanSpace ℝ (Fin 3) → M, IsOpenEmbedding φ ∧
      IsTopologicallyOrientationPreserving (standardOrientation 3) o φ ∧
      φ ⁻¹' U = {v | v 2 ≤ 0} ∧ φ ⁻¹' V = {v | 0 ≤ v 2} ∧ φ 0 = e (torusBase, 0) ∧
      ∀ s : ℝ, φ (EuclideanSpace.single 0 s) =
          e ((Circle.exp (Real.pi + Real.arctan s / 4), Circle.exp Real.pi), 0) ∧
        φ (EuclideanSpace.single 1 s) =
          e ((Circle.exp Real.pi, Circle.exp (Real.pi + Real.arctan s / 4)), 0) := by
  set φ := (e ∘ thickCoord) ∘ cornerAngles
  have hw : ∀ v, IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ cornerAngles v := fun v => by
    refine isLocalDiffeomorphAt_of_bijective_mfderiv isOpen_univ
      contDiff_cornerAngles.contMDiff.contMDiffOn (mem_univ _) ?_
    rw [mfderiv_eq_fderiv]
    exact ((fderiv ℝ cornerAngles v).toContinuousLinearEquivOfDetNeZero
      (det_fderiv_cornerAngles_pos v).ne').bijective
  have hlocal : IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ φ := fun v =>
    (hw v).comp _ _ (he.isLocalDiffeomorphAt_comp_thickCoord (cornerAngles_mem v)).1
  have h2 : ∀ v, (thickCoord (cornerAngles v)).2 = v 2 := fun v => by
    simp [thickCoord, cornerAngles, GenusOne.squash]
  refine ⟨φ, .of_continuous_injective_isOpenMap hlocal.contMDiff.continuous (fun v w h =>
      injective_thickCoord_cornerAngles (he.injOn (cornerAngles_mem v) (cornerAngles_mem w) h))
      hlocal.isLocalHomeomorph.isOpenMap,
    isTopologicallyOrientationPreserving_of_mdifferentiable
      (hlocal.contMDiff.mdifferentiable (by simp)) fun v => ?_,
    Set.ext fun v => ?_, Set.ext fun v => ?_, ?_, fun s => ⟨?_, ?_⟩⟩
  · have hd := he.isLocalDiffeomorphAt_comp_thickCoord (cornerAngles_mem v)
    refine hd.2.comp (f := cornerAngles) ?_ (hd.1.mdifferentiableAt (by simp))
      ((hw v).mdifferentiableAt (by simp))
    rw [GraphSplitting.preservesOrientationAt_iff_det_pos]
    exact det_fderiv_cornerAngles_pos v
  · exact (hs.mem_left _ (cornerAngles_mem v)).trans (by rw [h2]; rfl)
  · exact (hs.mem_right _ (cornerAngles_mem v)).trans (by rw [h2]; rfl)
  · exact congrArg e (by simp [thickCoord, cornerAngles, GenusOne.squash, torusBase])
  · exact congrArg e (by simp [thickCoord, cornerAngles, GenusOne.squash, add_comm])
  · exact congrArg e (by simp [thickCoord, cornerAngles, GenusOne.squash, add_comm])

end Canon.CassonHeegaard

end
