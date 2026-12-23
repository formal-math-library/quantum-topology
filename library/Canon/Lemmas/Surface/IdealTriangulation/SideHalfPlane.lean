/-
A half-plane model of a side of a smooth triangle.
-/
import Canon.Lemmas.SLnSkein.WebCurve
import Canon.Lemmas.Skein.StripGluing
import Canon.Lemmas.Surface.IdealTriangulation.DisjointFaces
import Canon.Lemmas.Surface.IdealTriangulationBoundary
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# A half-plane model of a side of a triangle

The closed half-plane is mapped onto the interior of a triangle and one open side `a` by
`(x, y) ↦ (1 - P) v (a + 2) + P ((1 - Q) v a + Q v (a + 1))`, where `P = 1 / (1 + x)`,
`Q = 1 / (1 + exp y)` and `v k` is the vertex `k`.  It preserves the orientation, so the parameter
of a side point falls as the height `y` on the boundary line grows.

## Main definitions and statements

* `Surface.SideHalfPlane.planeMap a`: the map, in the coordinates of the plane triangle.
* `Surface.IdealTriangulation.IsSmooth.exists_sideModel`: an orientation-preserving embedding of
  the half-plane onto a face without two of its sides, with a smooth inverse.
-/

open scoped Manifold ContDiff Topology
open Set Module Real

noncomputable section

namespace Surface.SideHalfPlane

/-- The vertices of the plane triangle. -/
def vertex : Fin 3 → EuclideanSpace ℝ (Fin 2) :=
  ![0, EuclideanSpace.single 0 1, EuclideanSpace.single 1 1]

/-- The weight `1 / (1 + x)` of the side `a`. -/
def sideWeight (z : EuclideanSpace ℝ (Fin 2)) : ℝ := (1 + z 0)⁻¹

/-- The position `1 / (1 + exp y)` along the side. -/
def alongSide (z : EuclideanSpace ℝ (Fin 2)) : ℝ := (1 + exp (z 1))⁻¹

/-- The map of the half-plane into the plane triangle whose boundary line is the side `a`. -/
def planeMap (a : Fin 3) (z : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  vertex (a + 2) + sideWeight z • (vertex a - vertex (a + 2)) +
    (sideWeight z * alongSide z) • (vertex (a + 1) - vertex a)

variable {a : Fin 3} {z : EuclideanSpace ℝ (Fin 2)}

/-- The barycentric coordinates of the image. -/
theorem planeToTriangle_planeMap (a : Fin 3) (z : EuclideanSpace ℝ (Fin 2)) :
    planeToTriangle (planeMap a z) (a + 2) = 1 - sideWeight z ∧
      planeToTriangle (planeMap a z) (a + 1) = sideWeight z * alongSide z ∧
      planeToTriangle (planeMap a z) a = sideWeight z * (1 - alongSide z) := by
  fin_cases a <;> simp [planeMap, planeToTriangle, vertex] <;> ring_nf <;> simp

/-- The position along the side lies strictly between zero and one. -/
theorem alongSide_mem (z : EuclideanSpace ℝ (Fin 2)) : alongSide z ∈ Ioo (0 : ℝ) 1 := by
  have := exp_pos (z 1)
  exact ⟨inv_pos.2 (by linarith), inv_lt_one_of_one_lt₀ (by linarith)⟩

/-- On the half-plane the weight of the side is positive and at most one. -/
theorem sideWeight_mem (hz : 0 ≤ z 0) : sideWeight z ∈ Ioc (0 : ℝ) 1 :=
  ⟨inv_pos.2 (by linarith), inv_le_one_of_one_le₀ (by linarith)⟩

/-- The weight of the side is one exactly on the boundary line. -/
theorem sideWeight_eq_one_iff : sideWeight z = 1 ↔ z 0 = 0 := by
  simp [sideWeight]

/-- The image lies in the triangle, off the sides other than `a`. -/
theorem planeMap_spec (a : Fin 3) (hz : 0 ≤ z 0) :
    planeToTriangle (planeMap a z) ∈ idealTriangle ∧
      (z 0 = 0 → planeToTriangle (planeMap a z) (a + 2) = 0) ∧
      (0 < z 0 → ∀ i, 0 < planeToTriangle (planeMap a z) i) := by
  obtain ⟨h2, h1, h0⟩ := planeToTriangle_planeMap a z
  obtain ⟨hP, hP1⟩ := sideWeight_mem hz
  obtain ⟨hQ, hQ1⟩ := alongSide_mem z
  have ha : 0 < planeToTriangle (planeMap a z) a := h0 ▸ mul_pos hP (by linarith)
  have hb : 0 < planeToTriangle (planeMap a z) (a + 1) := h1 ▸ mul_pos hP hQ
  have hc : 0 ≤ planeToTriangle (planeMap a z) (a + 2) := h2 ▸ sub_nonneg.2 hP1
  have hcases : ∀ i : Fin 3, i = a ∨ i = a + 1 ∨ i = a + 2 :=
    (by decide : ∀ a i : Fin 3, i = a ∨ i = a + 1 ∨ i = a + 2) a
  have hsum : planeToTriangle (planeMap a z) a + planeToTriangle (planeMap a z) (a + 1) +
      planeToTriangle (planeMap a z) (a + 2) = 1 := by
    fin_cases a <;> simp [planeToTriangle]
    all_goals ring
  refine ⟨⟨⟨fun i => ?_, ?_⟩, fun i => ?_⟩, fun h => ?_, fun h i => ?_⟩
  · rcases hcases i with rfl | rfl | rfl <;> linarith
  · simp [planeToTriangle, Fin.sum_univ_three]
    ring
  · intro e
    rcases hcases i with rfl | rfl | rfl <;> linarith
  · rw [h2, sideWeight_eq_one_iff.2 h, sub_self]
  · have : sideWeight z < 1 := inv_lt_one_of_one_lt₀ (by linarith)
    rcases hcases i with rfl | rfl | rfl <;> linarith

/-- The map is injective. -/
theorem eq_of_planeMap_eq {w : EuclideanSpace ℝ (Fin 2)} (hw : 0 ≤ w 0)
    (h : planeMap a z = planeMap a w) : z = w := by
  obtain ⟨h2, h1, -⟩ := planeToTriangle_planeMap a z
  obtain ⟨h2', h1', -⟩ := planeToTriangle_planeMap a w
  have hP : sideWeight z = sideWeight w := by rw [h] at h2; linarith
  have hQ : alongSide z = alongSide w := by
    rw [h, h1', hP] at h1
    exact (mul_left_cancel₀ (sideWeight_mem hw).1.ne' h1).symm
  simp only [sideWeight, alongSide, inv_inj, add_right_inj, exp_eq_exp] at hP hQ
  ext i
  fin_cases i
  · exact hP
  · exact hQ

/-- The map is smooth on the half-plane, with a positive Jacobian determinant. -/
theorem planeMap_deriv (a : Fin 3) (hz : 0 ≤ z 0) :
    ContDiffAt ℝ ∞ (planeMap a) z ∧
      ∃ A : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2),
        HasFDerivAt (planeMap a) A z ∧
          0 < A (EuclideanSpace.single 0 1) 0 * A (EuclideanSpace.single 1 1) 1 -
            A (EuclideanSpace.single 1 1) 0 * A (EuclideanSpace.single 0 1) 1 := by
  have hx : 1 + z 0 ≠ 0 := by linarith
  have hy : 1 + exp (z 1) ≠ 0 := by linarith [exp_pos (z 1)]
  have c0 := PiLp.hasFDerivAt_apply (𝕜 := ℝ) (E := fun _ : Fin 2 => ℝ) 2 z 0
  have c1 := PiLp.hasFDerivAt_apply (𝕜 := ℝ) (E := fun _ : Fin 2 => ℝ) 2 z 1
  have hP : HasFDerivAt sideWeight _ z :=
    (hasDerivAt_inv hx).comp_hasFDerivAt z (c0.const_add 1)
  have hQ : HasFDerivAt alongSide _ z :=
    (hasDerivAt_inv hy).comp_hasFDerivAt z (c1.exp.const_add 1)
  have hA : HasFDerivAt (planeMap a) _ z :=
    ((hP.smul_const (vertex a - vertex (a + 2))).const_add (vertex (a + 2))).add
      ((hP.mul hQ).smul_const (vertex (a + 1) - vertex a))
  refine ⟨?_, _, hA, ?_⟩
  · have h1 : ContDiffAt ℝ ∞ sideWeight z := by
      unfold sideWeight
      fun_prop (disch := exact hx)
    have h2 : ContDiffAt ℝ ∞ alongSide z := by
      unfold alongSide
      fun_prop (disch := exact hy)
    unfold planeMap
    fun_prop
  · have goal : 0 < ((1 + z 0)⁻¹) ^ 3 * exp (z 1) * ((1 + exp (z 1))⁻¹) ^ 2 := by positivity
    refine goal.trans_eq ?_
    fin_cases a <;> simp [vertex, sideWeight, alongSide] <;> field_simp
    all_goals ring

end Surface.SideHalfPlane

namespace Surface.IdealTriangulation

open SideHalfPlane Skein

variable {F E D : Type*} [TopologicalSpace D] [ChartedSpace (EuclideanHalfSpace 2) D]
  [IsManifold (𝓡∂ 2) ∞ D] {o : Manifold.Orientation (𝓡∂ 2) D} {τ : IdealTriangulation D F E}

/-- **The half-plane model of a side.**  In a surface with a smooth ideal triangulation in which
no two sides are glued, the closed half-plane is mapped by an orientation-preserving embedding
onto a face without its sides other than `a`; the inverse is smooth there, and higher points of
the boundary line have smaller parameters on the side. -/
theorem IsSmooth.exists_sideModel (hτ : τ.IsSmooth (𝓡∂ 2) o)
    (hside : Function.Injective fun p : F × Fin 3 => τ.side p.1 p.2) (f : F) (a : Fin 3) :
    ∃ (ψ : EuclideanHalfSpace 2 → D) (χ : D → EuclideanHalfSpace 2),
      ContMDiff (𝓡∂ 2) (𝓡∂ 2) ∞ ψ ∧ halfPlaneOrientation.Preserves o ψ ∧ Function.Injective ψ ∧
      (∀ x, ψ x ∈ (𝓡∂ 2).boundary D ↔ x.1 0 = 0) ∧
      (∀ x x' u u', τ.IsSidePoint f a u (ψ x) → τ.IsSidePoint f a u' (ψ x') →
        (u < u' ↔ x'.1 1 < x.1 1)) ∧
      ∀ s ∈ τ.faceSet f, (s ∈ (𝓡∂ 2).boundary D → s ∈ τ.edgeSet (τ.side f a)) →
        ψ (χ s) = s ∧ ContMDiffAt (𝓡∂ 2) (𝓡∂ 2) ∞ χ s := by
  obtain ⟨h, hh, hhv⟩ := hτ.exists_contMDiffAt_planeInverse hside f
  obtain ⟨hrank, hfaces⟩ := hτ
  obtain ⟨g, hg, hgs, hgb⟩ := hfaces f
  have hT : ∀ x : EuclideanHalfSpace 2,
      planeMap a x.1 ∈ planeToTriangle ⁻¹' idealTriangle := fun x => (planeMap_spec a x.2).1
  let ψ : EuclideanHalfSpace 2 → D := fun x => g (planeMap a x.1)
  let J : D → EuclideanSpace ℝ (Fin 2) := fun s =>
    !₂[planeToTriangle (h s) (a + 2) / (1 - planeToTriangle (h s) (a + 2)),
      log (planeToTriangle (h s) a / planeToTriangle (h s) (a + 1))]
  have hψ : ∀ x, ψ x = τ.faceMap f ⟨planeToTriangle (planeMap a x.1), hT x⟩ := fun x =>
    hg _ (hT x)
  have hpar : ∀ x u, τ.IsSidePoint f a u (ψ x) → u = (1 + exp (x.1 1))⁻¹ := by
    rintro x u ⟨y, hy2, hy1, hy⟩
    obtain ⟨h2, h1, -⟩ := planeToTriangle_planeMap a x.1
    obtain rfl := ((faceMap_eq_faceMap_iff_of_injective hside).1 (hy.trans (hψ x))).2
    simp only at hy2 hy1
    rw [h2] at hy2
    rw [← hy1, h1, show sideWeight x.1 = 1 by linarith, one_mul]
    rfl
  refine ⟨ψ, fun s => (𝓡∂ 2).symm (J s), hgs.comp_contMDiff (fun x =>
      ((planeMap_deriv a x.2).1.contMDiffAt).comp x ((𝓡∂ 2).contMDiff).contMDiffAt) hT,
    fun x => ?_, fun x y hxy => ?_, fun x => ?_, fun x x' u u' hu hu' => ?_, fun s hs hsb => ?_⟩
  · obtain ⟨A, hA, hdet⟩ := (planeMap_deriv a x.2).2
    obtain ⟨b, hb, hbo⟩ := hgb _ (hT x)
    have hgd := ((hgs _ (hT x)).mdifferentiableWithinAt (by simp)).hasMFDerivWithinAt
    have hq : HasMFDerivAt (𝓡∂ 2) (𝓡 2) (fun y : EuclideanHalfSpace 2 => planeMap a y.1) x
        (A.comp (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2)))) :=
      hA.hasMFDerivAt.comp x (ModelWithCorners.hasMFDerivAt (I := 𝓡∂ 2))
    have hbas : ∀ i, (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis i =
        EuclideanSpace.single i (1 : ℝ) := fun i => by
      rw [OrthonormalBasis.coe_toBasis, EuclideanSpace.basisFun_apply]
    have hd : HasMFDerivAt (𝓡∂ 2) (𝓡∂ 2) ψ x
        ((mfderivWithin (𝓡 2) (𝓡∂ 2) g (planeToTriangle ⁻¹' idealTriangle)
          (planeMap a x.1)).comp (A.comp (ContinuousLinearMap.id ℝ _))) := by
      rw [← hasMFDerivWithinAt_univ]
      exact HasMFDerivWithinAt.comp x hgd hq.hasMFDerivWithinAt fun y _ => hT y
    refine Manifold.Orientation.preservesAt_of_basis_det_pos finrank_euclideanSpace_fin hrank
      (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis b (Basis.orientation_reindex _ _).symm
      hbo.symm ?_
    rw [hd.mfderiv]
    have hG : ∀ v : EuclideanSpace ℝ (Fin 2),
        mfderivWithin (𝓡 2) (𝓡∂ 2) g (planeToTriangle ⁻¹' idealTriangle) (planeMap a x.1) v =
          v 0 • b 0 + v 1 • b 1 := fun v => by
      have e : v = v 0 • EuclideanSpace.single 0 1 + v 1 • EuclideanSpace.single 1 1 := by
        ext i
        fin_cases i <;> simp
      rw [hb 0, hb 1]
      conv_lhs => rw [e]
      exact (map_add _ _ _).trans (congrArg₂ _ (map_smul _ _ _) (map_smul _ _ _))
    refine lt_of_lt_of_eq hdet (Eq.trans ?_ (congrArg b.det (funext fun i =>
      (hG (A (EuclideanSpace.single i 1))).symm.trans (congrArg _ (congrArg A (hbas i).symm)))))
    rw [Basis.det_apply, Matrix.det_fin_two]
    simp [Basis.toMatrix_apply]
  · rw [hψ, hψ] at hxy
    have e := congrArg (fun z : idealTriangle => triangleToPlane z.1)
      ((faceMap_eq_faceMap_iff_of_injective hside).1 hxy).2
    simp only [triangleToPlane_planeToTriangle] at e
    exact Subtype.ext (eq_of_planeMap_eq y.2 e)
  · rw [mem_boundary_iff (T := τ), hψ]
    refine ⟨fun ⟨e, _, he⟩ => ?_, fun hx => ⟨_, isBoundaryEdge_of_injective hside _,
      τ.faceMap_mem_edgeSet ((planeMap_spec a x.2).2.1 hx)⟩⟩
    by_contra hx
    exact τ.faceMap_notMem_edgeSet_of_pos
      ((planeMap_spec a x.2).2.2 (lt_of_le_of_ne x.2 (Ne.symm hx))) e he
  · rw [hpar x u hu, hpar x' u' hu', inv_lt_inv₀ (by positivity) (by positivity),
      add_lt_add_iff_left, exp_lt_exp]
  · obtain ⟨hp, hps⟩ := hhv s hs
    set b := planeToTriangle (h s) with hb
    have hc2 : ∀ k : Fin 3, b (k + 2) = 0 → k = a := fun k hk => by
      have he : τ.faceMap f ⟨b, hp⟩ ∈ τ.edgeSet (τ.side f k) := τ.faceMap_mem_edgeSet hk
      rw [hps] at he
      obtain ⟨g', k', y, hk', hy, hys⟩ := hsb
        (edgeSet_subset_boundary (isBoundaryEdge_of_injective hside _) he)
      obtain ⟨rfl, rfl⟩ := (faceMap_eq_faceMap_iff_of_injective hside).1 (hys.trans hps.symm)
      obtain rfl : k' = a := congrArg Prod.snd (hside (a₁ := (g', k')) (a₂ := (g', a)) hk')
      exact side_unique hp hk hy
    have hsum := idealTriangle_sum hp a
    have n2 := idealTriangle_nonneg hp (a + 2)
    have hpa : 0 < b a ∧ 0 < b (a + 1) := by
      refine ⟨(idealTriangle_nonneg hp _).lt_of_ne' fun e => ?_,
        (idealTriangle_nonneg hp _).lt_of_ne' fun e => ?_⟩
      · have := hc2 (a + 1) (by rwa [(by decide : ∀ k : Fin 3, k + 1 + 2 = k) a])
        exact absurd this ((by decide : ∀ k : Fin 3, k + 1 ≠ k) a)
      · have := hc2 (a + 2) (by rwa [(by decide : ∀ k : Fin 3, k + 2 + 2 = k + 1) a])
        exact absurd this ((by decide : ∀ k : Fin 3, k + 2 ≠ k) a)
    have hlt : 0 < 1 - b (a + 2) := by linarith [hpa.1, hpa.2]
    have hJ0 : 0 ≤ J s 0 := div_nonneg n2 hlt.le
    have hval : ((𝓡∂ 2).symm (J s)).1 = J s :=
      (𝓡∂ 2).right_inv (by rw [range_modelWithCornersEuclideanHalfSpace]; exact hJ0)
    refine ⟨?_, ?_⟩
    · refine (hψ _).trans ((congrArg (τ.faceMap f) (Subtype.ext ?_)).trans hps)
      have hP : sideWeight (J s) = 1 - b (a + 2) := by
        simp only [sideWeight, J, ← hb]
        simp
        field_simp
        ring
      have hQ : alongSide (J s) = b (a + 1) / (1 - b (a + 2)) := by
        show (1 + exp (log (b a / b (a + 1))))⁻¹ = _
        rw [exp_log (div_pos hpa.1 hpa.2), show 1 - b (a + 2) = b (a + 1) + b a by linarith,
          one_add_div hpa.2.ne', inv_div]
      show planeToTriangle (planeMap a ((𝓡∂ 2).symm (J s)).1) = b
      rw [hval]
      obtain ⟨h2, h1, h0⟩ := planeToTriangle_planeMap a (J s)
      rw [hP, hQ] at h1 h0
      rw [hP] at h2
      funext i
      have hcases : ∀ a i : Fin 3, i = a ∨ i = a + 1 ∨ i = a + 2 := by decide
      rcases hcases a i with rfl | rfl | rfl
      · rw [h0]; field_simp; linarith
      · rw [h1]; field_simp
      · rw [h2]; ring
    · have hJs : ContMDiffAt (𝓡∂ 2) (𝓡 2) ∞ J s := by
        have hJ' : ContDiffAt ℝ ∞ (fun z : EuclideanSpace ℝ (Fin 2) =>
            (!₂[planeToTriangle z (a + 2) / (1 - planeToTriangle z (a + 2)),
              log (planeToTriangle z a / planeToTriangle z (a + 1))] :
              EuclideanSpace ℝ (Fin 2))) (h s) := by
          have hc : ∀ i, ContDiffAt ℝ ∞ (fun z => planeToTriangle z i) (h s) := fun i => by
            fin_cases i <;> simp [planeToTriangle] <;> fun_prop
          rw [contDiffAt_euclidean]
          intro i
          fin_cases i
          · exact (hc _).div (contDiffAt_const.sub (hc _)) hlt.ne'
          · exact ((hc _).div (hc _) hpa.2.ne').log (div_pos hpa.1 hpa.2).ne'
        exact hJ'.contMDiffAt.comp s (hh s hs)
      have hr : ∀ᶠ y in 𝓝 s, J y ∈ range (𝓡∂ 2) := by
        filter_upwards [(isOpen_faceSet_of_injective hside f).mem_nhds hs] with y hy
        rw [range_modelWithCornersEuclideanHalfSpace]
        exact div_nonneg (idealTriangle_nonneg (hhv y hy).1 _)
          (sub_nonneg.2 (idealTriangle_lt_one (hhv y hy).1 _).le)
      exact (ContMDiffWithinAt.comp' s ((𝓡∂ 2).contMDiffOn_symm (J s) hr.self_of_nhds)
        hJs.contMDiffWithinAt).contMDiffAt (by rw [univ_inter]; exact hr)

end Surface.IdealTriangulation
