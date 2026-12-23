/-
Diffeomorphisms that move the discs of one solid torus of a tube.
-/
import Canon.Lemmas.Knot.TubePreserves
import Canon.Lemmas.Knot.TubeTopology
import Canon.Lemmas.Manifold.LocalRightInverse
import Canon.Lemmas.Manifold.MovePoints
import Canon.Lemmas.Manifold.SmoothDomain
import Canon.Manifold3.OrientedSurgery

/-!
# Moving the discs of a solid torus

A diffeomorphism of the plane which is the identity far from the origin acts on each disc of one
solid torus of a tube, and so gives a diffeomorphism of the manifold.

## Main results

* `Knot.Tube.exists_diffeomorph_disc`: the diffeomorphism.
* `Complex.exists_diffeomorph_half`: a diffeomorphism of the plane taking `1/2` to `0`, the
  identity outside the unit disc.
-/

open Set Filter Topology Metric Module
open scoped Manifold ContDiff

noncomputable section

/-- An orientation-preserving diffeomorphism of the plane, the identity outside the unit disc,
that takes `1/2` to `0`. -/
theorem Complex.exists_diffeomorph_half :
    ∃ ψ : ℂ ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ ℂ, ψ (1 / 2) = 0 ∧ (∀ z, 1 < ‖z‖ → ψ z = z) ∧
      ∀ z, 0 < LinearMap.det (fderiv ℝ ψ z : ℂ →ₗ[ℝ] ℂ) := by
  obtain ⟨φ, hφ, hout, hor, -⟩ := Manifold.exists_diffeomorph_apply_eq_of_isPreconnected
    (I := 𝓘(ℝ, ℂ)) (M := ℂ) isOpen_ball (convex_ball (0 : ℂ) 1).isPreconnected
    (fun _ _ => BoundarylessManifold.isInteriorPoint)
    (a := (1 / 2 : ℂ)) (b := 0) (by simp; norm_num) (by simp)
  refine ⟨φ, hφ, fun z hz => hout z (by simp [hz.le]), fun z => ?_⟩
  let o : _root_.Orientation ℝ ℂ (Fin (finrank ℝ ℂ)) :=
    (Module.finBasis ℝ ℂ).orientation
  obtain ⟨A, hA, hAo⟩ := hor (Manifold.Orientation.ofModel 𝓘(ℝ, ℂ) o) z
  let A' : ℂ ≃ₗ[ℝ] ℂ := A
  have h1 : _root_.Orientation.map (Fin (finrank ℝ ℂ)) A' o = o :=
    (Manifold.Orientation.reindex_finCongr_self _ _).symm.trans hAo
  have h2 : (A' : ℂ →ₗ[ℝ] ℂ) = (fderiv ℝ φ z : ℂ →ₗ[ℝ] ℂ) := LinearMap.ext fun v => by
    rw [← mfderiv_eq_fderiv]
    exact hA v
  rw [← h2]
  exact (_root_.Orientation.map_eq_iff_det_pos o A' (by simp)).1 h1

namespace Knot.Tube

variable {n : ℕ} {Y : Type*} [TopologicalSpace Y] [T2Space Y]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y] {L : Link (𝓡 3) Y n}

open Classical in
/-- The map that applies `ψ` in each disc of the `j`-th solid torus and fixes all other points. -/
def discMove (T : Tube L) (j : Fin n) (ψ : ℂ → ℂ) (y : Y) : Y :=
  if h : ∃ x, T j x = y then T j (h.choose.1, ψ h.choose.2) else y

omit [T2Space Y] [IsManifold (𝓡 3) ∞ Y] in
/-- The moved points. -/
theorem discMove_apply (T : Tube L) (j : Fin n) (ψ : ℂ → ℂ) (t : ℝ) (z : ℂ) :
    T.discMove j ψ (T j (t, z)) = T j (t, ψ z) := by
  have h : ∃ x, T j x = T j (t, z) := ⟨_, rfl⟩
  rw [discMove, dif_pos h]
  obtain ⟨-, h2, h3⟩ := T.injective h.choose_spec
  exact T.apply_eq_iff.2 ⟨rfl, congrArg ψ h2, h3⟩

omit [T2Space Y] [IsManifold (𝓡 3) ∞ Y] in
/-- The points outside the moved discs are fixed. -/
theorem discMove_of_forall_ne (T : Tube L) (j : Fin n) {ψ : ℂ → ℂ} {R : ℝ}
    (hψ : ∀ z, R < ‖z‖ → ψ z = z) {y : Y} (h : ∀ t z, ‖z‖ ≤ R → T j (t, z) ≠ y) :
    T.discMove j ψ y = y := by
  by_cases hy : ∃ x, T j x = y
  · obtain ⟨⟨t, z⟩, rfl⟩ := hy
    rw [discMove_apply, hψ z (lt_of_not_ge fun hz => h t z hz rfl)]
  · exact dif_neg hy

omit [IsManifold (𝓡 3) ∞ Y] in
/-- The discs of radius at most `R` of one solid torus form a closed set. -/
theorem isClosed_image_disc (T : Tube L) (j : Fin n) (R : ℝ) :
    IsClosed {y | ∃ t z, ‖z‖ ≤ R ∧ T j (t, z) = y} := by
  have h : {y | ∃ t z, ‖z‖ ≤ R ∧ T j (t, z) = y} =
      T j '' (Icc 0 (2 * Real.pi) ×ˢ closedBall (0 : ℂ) R) := by
    refine Subset.antisymm ?_ ?_
    · rintro _ ⟨t, z, hz, rfl⟩
      have h2 : (0 : ℝ) < 2 * Real.pi := Real.two_pi_pos
      refine ⟨(toIcoMod h2 0 t, z), ⟨?_, by simpa using hz⟩, T.apply_eq_iff.2 ⟨rfl, rfl, ?_⟩⟩
      · have h3 := toIcoMod_mem_Ico' h2 t
        exact ⟨h3.1, h3.2.le⟩
      · refine ⟨-toIcoDiv h2 0 t, ?_⟩
        have h3 := toIcoMod_add_toIcoDiv_zsmul h2 0 t
        rw [zsmul_eq_mul] at h3
        push_cast
        linarith
    · rintro _ ⟨⟨t, z⟩, ⟨-, hz⟩, rfl⟩
      exact ⟨t, z, by simpa using hz, rfl⟩
  rw [h]
  exact ((isCompact_Icc.prod (isCompact_closedBall 0 R)).image (T.continuous j)).isClosed

omit [IsManifold (𝓡 3) ∞ Y] in
/-- Moving the discs by a smooth map that is the identity far from the origin is smooth. -/
theorem contMDiff_discMove (T : Tube L) (j : Fin n) {ψ : ℂ → ℂ} {R : ℝ} (hψs : ContDiff ℝ ∞ ψ)
    (hψ : ∀ z, R < ‖z‖ → ψ z = z) : ContMDiff (𝓡 3) (𝓡 3) ∞ (T.discMove j ψ) := by
  intro y
  by_cases hy : ∃ t z, ‖z‖ ≤ R ∧ T j (t, z) = y
  · obtain ⟨t, z, -, rfl⟩ := hy
    refine Manifold.contMDiffAt_of_comp_eventuallyEq (f := T j)
      (f' := T j ∘ fun x : ℝ × ℂ => (x.1, ψ x.2)) (by simp) (T.contMDiff_self j _)
      (T.mfderiv_self_bijective j _) ?_
      (Eventually.of_forall fun x => discMove_apply T j ψ x.1 x.2)
    exact ((T.contMDiff_self j).comp
      (contDiff_fst.prodMk (hψs.comp contDiff_snd)).contMDiff).contMDiffAt
  · refine contMDiffAt_id.congr_of_eventuallyEq ?_
    filter_upwards [(T.isClosed_image_disc j R).isOpen_compl.mem_nhds hy] with y' hy'
    exact discMove_of_forall_ne T j hψ fun t z hz h => hy' ⟨t, z, hz, h⟩

/-- **Moving the discs of one solid torus.**  A diffeomorphism of the plane with positive
determinant which is the identity outside the disc of radius `R` gives a diffeomorphism of the
manifold which preserves the orientation of a tube. -/
theorem exists_diffeomorph_disc (T : Tube L) (j : Fin n)
    (ψ : ℂ ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ ℂ) {R : ℝ} (hψ : ∀ z, R < ‖z‖ → ψ z = z)
    (hdet : ∀ z, 0 < LinearMap.det (fderiv ℝ ψ z : ℂ →ₗ[ℝ] ℂ))
    {oY : Manifold.Orientation (𝓡 3) Y} (hT : T.PreservesOrientation oY) :
    ∃ Φ : Y ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ Y, (∀ t z, Φ (T j (t, z)) = T j (t, ψ z)) ∧
      (∀ y, (∀ t z, ‖z‖ ≤ R → T j (t, z) ≠ y) → Φ y = y) ∧ oY.Preserves oY Φ := by
  have hψ' : ∀ z, R < ‖z‖ → ψ.symm z = z := fun z hz => by
    have h := congrArg ψ.symm (hψ z hz)
    rw [ψ.symm_apply_apply] at h
    exact h.symm
  have hinv : ∀ (f g : ℂ → ℂ), (∀ z, g (f z) = z) → (∀ z, R < ‖z‖ → f z = z) →
      (∀ z, R < ‖z‖ → g z = z) → ∀ y, T.discMove j g (T.discMove j f y) = y := by
    intro f g hgf hf hg y
    by_cases hy : ∃ x, T j x = y
    · obtain ⟨⟨t, z⟩, rfl⟩ := hy
      rw [discMove_apply, discMove_apply, hgf]
    · have h : ∀ t z, ‖z‖ ≤ R → T j (t, z) ≠ y := fun t z _ e => hy ⟨_, e⟩
      rw [discMove_of_forall_ne T j hf h, discMove_of_forall_ne T j hg h]
  have hψs : ContDiff ℝ ∞ ψ := contMDiff_iff_contDiff.1 ψ.contMDiff
  let Φ : Y ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ Y :=
    { toFun := T.discMove j ψ
      invFun := T.discMove j ψ.symm
      left_inv := hinv ψ ψ.symm ψ.symm_apply_apply hψ hψ'
      right_inv := hinv ψ.symm ψ ψ.apply_symm_apply hψ' hψ
      contMDiff_toFun := T.contMDiff_discMove j hψs hψ
      contMDiff_invFun :=
        T.contMDiff_discMove j (contMDiff_iff_contDiff.1 ψ.symm.contMDiff) hψ' }
  refine ⟨Φ, fun t z => discMove_apply T j ψ t z,
    fun y hy => discMove_of_forall_ne T j hψ hy, fun y => ?_⟩
  have hΦd : MDifferentiableAt (𝓡 3) (𝓡 3) Φ y := Φ.contMDiff.mdifferentiableAt (by simp)
  by_cases hy : ∃ t z, ‖z‖ ≤ R ∧ T j (t, z) = y
  · obtain ⟨t, z, -, rfl⟩ := hy
    have hd : HasFDerivAt (fun x : ℝ × ℂ => (x.1, ψ x.2))
        ((ContinuousLinearMap.id ℝ ℝ).prodMap (fderiv ℝ ψ z)) (t, z) :=
      (hasFDerivAt_id t).prodMap (t, z) ((hψs.differentiable (by simp)) z).hasFDerivAt
    refine Manifold.Orientation.PreservesAt.of_comp_right (j := T j) (ψ := Φ) (hT j _) ?_ hΦd
      ((T.contMDiff_self j).mdifferentiableAt (by simp))
    refine (Manifold.Orientation.PreservesAt.comp (g := T j)
      (f := fun x : ℝ × ℂ => (x.1, ψ x.2)) (hT j _) ?_
      ((T.contMDiff_self j).mdifferentiableAt (by simp))
      hd.differentiableAt.mdifferentiableAt).congr_of_eventuallyEq ?_
    · refine Manifold.Orientation.preservesAt_ofModel_of_det_pos _ ?_
      rw [hd.fderiv]
      change 0 < LinearMap.det ((LinearMap.id : ℝ →ₗ[ℝ] ℝ).prodMap (fderiv ℝ ψ z).toLinearMap)
      rw [LinearMap.det_prodMap, LinearMap.det_id, one_mul]
      exact hdet z
    · exact Eventually.of_forall fun x => (discMove_apply T j ψ x.1 x.2).symm
  · refine (oY.preservesAt_id y).congr_of_eventuallyEq ?_
    filter_upwards [(T.isClosed_image_disc j R).isOpen_compl.mem_nhds hy] with y' hy'
    exact (discMove_of_forall_ne T j hψ fun t z hz h => hy' ⟨t, z, hz, h⟩).symm

end Knot.Tube

end
