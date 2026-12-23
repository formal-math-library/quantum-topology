import Canon.Other.Proofs.Lemmas.Manifold.EdgeCollar.Lift
import Canon.Other.Proofs.Lemmas.Manifold.IdealFlip.TriangleBoundary
import Canon.Other.Proofs.Lemmas.Topology.Plane.SmoothStraightening

/-!
# Straightening a face along half bands of its sides

The lifts of half bands along the three sides are collars of the open standard triangle, so the
closed disc parametrises the triangle smoothly with positive Jacobian inside and, in the
coordinates of each band, up to the open side.

## Main results

* `Canon.IdealTriangulation.exists_straightFace_sides`
* `Canon.IdealTriangulation.exists_straightFace`
-/

noncomputable section

open Set Filter Metric Function
open scoped Topology ContDiff

namespace Canon

/-- A map of the plane with non-zero wedge is bijective. -/
lemma bijective_of_planeWedge_ne_zero {L : ℂ →L[ℝ] ℂ} (h : planeWedge (L 1) (L Complex.I) ≠ 0) :
    Bijective L := by
  have hi : Injective L := (injective_iff_map_eq_zero _).2 fun v hv => by
    have e : v.re • L 1 + v.im • L Complex.I = 0 := by
      rw [← map_smul, ← map_smul, ← map_add]
      convert hv using 2
      simp [Complex.re_add_im]
    have e₀ := congrArg Complex.re e
    have e₁ := congrArg Complex.im e
    simp at e₀ e₁
    refine Complex.ext (mul_right_cancel₀ h ?_) (mul_right_cancel₀ h ?_) <;>
      simp only [planeWedge, Complex.mul_im, Complex.conj_re, Complex.conj_im, Complex.zero_re,
        Complex.zero_im, zero_mul]
    · linear_combination (L Complex.I).im * e₀ - (L Complex.I).re * e₁
    · linear_combination (L 1).re * e₁ - (L 1).im * e₀
  exact ⟨hi, LinearMap.surjective_of_injective (f := L.toLinearMap) hi⟩

namespace IdealTriangulation

variable {S : MarkedSurface} (T : IdealTriangulation S)

namespace HalfBand

variable {T} {p : Fin T.numFaces × Fin 3} (B : T.HalfBand p)

/-- The lift of a half band as a collar of the open triangle in `ℂ`. -/
def collar : BoundaryCollar complexTriangleInterior where
  toFun z := planeToComplex (B.lift z)
  left := planeToComplex (stdTriangleVertex p.2)
  right := planeToComplex (stdTriangleVertex (p.2 + 1))
  continuousOn := planeToComplex.continuous.comp_continuousOn
    (B.continuousOn_lift.mono fun _ hz => hz.1)
  injOn := fun _ hv _ hw h => B.injOn_lift hv.1 hw.1 (planeToComplex.injective h)
  mapsTo _ hz := mem_image_of_mem _ (B.lift_mem_sector hz.1).1
  base_mem_frontier s := by
    rw [frontier_complexTriangleInterior]
    exact mem_image_of_mem _ (stdTriangleSide_subset_boundary _ (B.lift_mem_side s))
  contDiffOn z hz :=
    (planeToComplex.contDiff.contDiffAt.comp z (B.contDiffAt_lift hz.1).1).contDiffWithinAt
  det_pos z hz := by
    obtain ⟨hs, hpos⟩ := B.contDiffAt_lift hz.1
    rw [show fderiv ℝ (fun z => planeToComplex (B.lift z)) z = _ from
      (planeToComplex.hasFDerivAt.comp z (hs.differentiableAt (by simp)).hasFDerivAt).fderiv]
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
      planeWedge_planeToComplex]
    exact hpos
  tendsto_left := (planeToComplex.continuous.tendsto _).comp (B.tendsto_lift.1.comp
    (tendsto_id.prodMk (tendsto_principal.2 (Eventually.of_forall fun _ => self_mem_Ici))))
  tendsto_right := (planeToComplex.continuous.tendsto _).comp (B.tendsto_lift.2.comp
    (tendsto_id.prodMk (tendsto_principal.2 (Eventually.of_forall fun _ => self_mem_Ici))))
  left_notMem s h :=
    stdTriangleVertex_notMem_side _ _ (planeToComplex.injective h ▸ B.lift_mem_side s)
  right_notMem s h :=
    stdTriangleVertex_notMem_side _ _ (planeToComplex.injective h ▸ B.lift_mem_side s)
  left_mem_frontier := by
    rw [frontier_complexTriangleInterior]
    exact mem_image_of_mem _ (stdTriangleVertex_mem_boundary _)
  right_mem_frontier := by
    rw [frontier_complexTriangleInterior]
    exact mem_image_of_mem _ (stdTriangleVertex_mem_boundary _)

end HalfBand

/-- The open arc of one side misses the closed arc of another. -/
lemma disjoint_collar_arc (f : Fin T.numFaces) {ι : Type} {side : ι → Fin 3}
    (hside : Injective side) (B : ∀ i, T.HalfBand (f, side i)) :
    Pairwise fun i j => Disjoint (B i).collar.arc (B j).collar.closedArc := by
  intro i j hij
  rw [Set.disjoint_left]
  rintro _ ⟨s, rfl⟩ (⟨t, ht⟩ | h)
  · exact hij <| hside (eq_of_mem_side_of_mem_closedSector ((B i).lift_mem_side s)
      (planeToComplex.injective ht ▸ (B j).lift_mem_closedSector (z := (t, 0)) le_rfl))
  · rcases h with h | h <;>
      exact stdTriangleVertex_notMem_side _ _ (planeToComplex.injective h ▸ (B i).lift_mem_side s)

/-- A face has a parametrisation of the closed triangle by the closed disc that is smooth with
invertible differential inside and, in the coordinates of given half bands along some of its
sides, up to these open sides. -/
theorem exists_straightFace_sides (f : Fin T.numFaces) {ι : Type} [Finite ι] {side : ι → Fin 3}
    (hside : Injective side) (B : ∀ i, T.HalfBand (f, side i)) :
    ∃ F : ℂ → EuclideanSpace ℝ (Fin 2), ContinuousOn F (closedBall 0 1) ∧
      InjOn F (closedBall 0 1) ∧ F '' ball 0 1 = stdTriangleInterior ∧
      F '' closedBall 0 1 = stdTriangle ∧ ContDiffOn ℝ ∞ F (ball 0 1) ∧
      (∀ z ∈ ball (0 : ℂ) 1, Bijective (fderiv ℝ F z) ∧
        0 < fderiv ℝ F z 1 0 * fderiv ℝ F z Complex.I 1 -
          fderiv ℝ F z Complex.I 0 * fderiv ℝ F z 1 1) ∧
      ∀ m s ζ, ‖ζ‖ = 1 → F ζ = (B m).lift (s, 0) →
        ∃ G : ℂ → ℝ × ℝ, (∀ᶠ w in 𝓝 ζ, ContDiffAt ℝ ∞ G w) ∧ G ζ = (s, 0) ∧
          Bijective (fderiv ℝ G ζ) ∧
          ∀ᶠ w in 𝓝[closedBall 0 1] ζ, 0 ≤ (G w).2 ∧ (B m).lift (G w) = F w := by
  obtain ⟨F, hc, hi, him, -, hcl, hd, hdet, hG⟩ :=
    BoundaryCollar.exists_straightening (fun m => (B m).collar)
      isJordanDomain_complexTriangleInterior (T.disjoint_collar_arc f hside B)
  refine ⟨planeToComplex.symm ∘ F, planeToComplex.symm.continuous.comp_continuousOn hc,
    planeToComplex.symm.injective.comp_injOn hi, ?_, ?_,
    planeToComplex.symm.contDiff.comp_contDiffOn hd, fun z hz => ?_, fun m s ζ hζ h => ?_⟩
  · rw [image_comp, him, complexTriangleInterior, planeToComplex.symm_image_image]
  · rw [image_comp, hcl, closure_complexTriangleInterior, complexTriangle,
      planeToComplex.symm_image_image]
  · rw [((planeToComplex.symm.hasFDerivAt).comp z ((hd.contDiffAt
      (isOpen_ball.mem_nhds hz)).differentiableAt (by simp)).hasFDerivAt).fderiv]
    refine ⟨planeToComplex.symm.bijective.comp (bijective_of_planeWedge_ne_zero (hdet z hz).ne'),
      ?_⟩
    rw [← planeWedge_planeToComplex]
    simpa using hdet z hz
  · obtain ⟨G, hGs, hGζ, hGb, hev⟩ := hG m ζ s hζ (by
      show F ζ = planeToComplex ((B m).lift (s, 0))
      rw [← h, comp_apply, ContinuousLinearEquiv.apply_symm_apply])
    exact ⟨G, hGs, hGζ, hGb, hev.mono fun w hw => ⟨hw.1.1, by
      rw [comp_apply, ← hw.2]
      exact (planeToComplex.symm_apply_apply _).symm⟩⟩

/-- A face has a parametrisation of the closed triangle by the closed disc that is smooth with
invertible differential inside and, in the coordinates of given half bands along its sides, up to
the open sides. -/
theorem exists_straightFace (f : Fin T.numFaces) (B : ∀ m : Fin 3, T.HalfBand (f, m)) :
    ∃ F : ℂ → EuclideanSpace ℝ (Fin 2), ContinuousOn F (closedBall 0 1) ∧
      InjOn F (closedBall 0 1) ∧ F '' ball 0 1 = stdTriangleInterior ∧
      F '' closedBall 0 1 = stdTriangle ∧ ContDiffOn ℝ ∞ F (ball 0 1) ∧
      (∀ z ∈ ball (0 : ℂ) 1, Bijective (fderiv ℝ F z) ∧
        0 < fderiv ℝ F z 1 0 * fderiv ℝ F z Complex.I 1 -
          fderiv ℝ F z Complex.I 0 * fderiv ℝ F z 1 1) ∧
      ∀ m s ζ, ‖ζ‖ = 1 → F ζ = (B m).lift (s, 0) →
        ∃ G : ℂ → ℝ × ℝ, (∀ᶠ w in 𝓝 ζ, ContDiffAt ℝ ∞ G w) ∧ G ζ = (s, 0) ∧
          Bijective (fderiv ℝ G ζ) ∧
          ∀ᶠ w in 𝓝[closedBall 0 1] ζ, 0 ≤ (G w).2 ∧ (B m).lift (G w) = F w :=
  T.exists_straightFace_sides f (side := id) injective_id B

end IdealTriangulation

end Canon

end
