import Canon.Other.Proofs.Lemmas.Manifold.KirbyDiagram.FlowBall
import Canon.Other.Proofs.Lemmas.Manifold.KirbyDiagram.Dotted.LevelProjection
import Canon.Other.Proofs.Lemmas.Manifold.KirbyDiagram.Dotted.RadialGerm
import Canon.Other.Proofs.Lemmas.Manifold.Rokhlin.SliceMaps
import Canon.Other.Proofs.Lemmas.Manifold.Sphere.PolarCoordinates

/-!
# The section of a flow ball is a slice

In the stereographic coordinates of the sphere the lines of time and the coordinate directions make
positive coordinates of four-space, so the section of a positively embedded flow ball, read in
these coordinates off its closed set, is a slice of the field.

## Main definitions

* `Canon.FlowHandle.sphereLines G`: a map of `ℝ × S³` read in time and stereographic coordinates.

## Main results

* `Canon.FlowHandle.IsFlowBall.isFlowSlice_section`.
-/

noncomputable section

open Set Filter Function Metric Module Bundle TopologicalSpace
open scoped Manifold ContDiff Topology

namespace Canon.FlowHandle

/-- The first coordinate direction has no tail. -/
theorem sliceProj_single_zero (a : ℝ) : sliceProj 3 (EuclideanSpace.single 0 a) = 0 := by
  ext i; simp [Fin.succ_ne_zero]

/-- The tail of another coordinate direction. -/
theorem sliceProj_single_succ (i : Fin 3) (a : ℝ) :
    sliceProj 3 (EuclideanSpace.single i.succ a) = EuclideanSpace.single i a := by
  ext j; simp

/-- A map of the line and the sphere read in time and stereographic coordinates. -/
def sphereLines {W : Type*} (G : ℝ × SphereThree → W) (v : EuclideanSpace ℝ (Fin 4)) : W :=
  G (v 0, toSphereThree (sliceProj 3 v))

variable {W : Type*} [TopologicalSpace W] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) W]
  [IsManifold (𝓡 4) ∞ W] {G : ℝ × SphereThree → W} {v : EuclideanSpace ℝ (Fin 4)}

omit [IsManifold (𝓡 4) ∞ W] in
/-- A local diffeomorphism of the line and the sphere is smooth in these coordinates, with
bijective differential. -/
theorem contMDiffAt_sphereLines
    (hG : IsLocalDiffeomorphAt (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓡 4) ∞ G
      (v 0, toSphereThree (sliceProj 3 v))) :
    ContMDiffAt (𝓡 4) (𝓡 4) ∞ (sphereLines G) v ∧
      Bijective (differential (𝓡 4) (𝓡 4) (sphereLines G) v) := by
  have hG' : IsLocalDiffeomorphAt (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓡 4) ∞
      (fun z : ℝ × EuclideanSpace ℝ (Fin 3) => G (z.1, toSphereThree z.2)) (v 0, sliceProj 3 v) :=
    ((Diffeomorph.refl 𝓘(ℝ, ℝ) ℝ ∞).isLocalDiffeomorph (v 0)).prodMap
      (isLocalDiffeomorphAt_toSphereThree (sliceProj 3 v)) |>.comp (K := 𝓡 4) (P := W) hG
  have hs := ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 4)).hasFDerivAt (x := v)).hasMFDerivAt.prodMk
    ((sliceProj 3).hasFDerivAt (x := v)).hasMFDerivAt
  have hc : ContMDiffAt (𝓡 4) (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞
      (fun w : EuclideanSpace ℝ (Fin 4) => (w 0, sliceProj 3 w)) v :=
    ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 4)).contDiff.contMDiff.contMDiffAt).prodMk
      (sliceProj 3).contDiff.contMDiff.contMDiffAt
  refine ⟨(hG'.contMDiffAt.comp v hc :), ?_⟩
  have hd : differential (𝓡 4) (𝓡 4) (sphereLines G) v =
      (differential (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓡 4)
        (fun z : ℝ × EuclideanSpace ℝ (Fin 3) => G (z.1, toSphereThree z.2)) (v 0,
            sliceProj 3 v)).comp
          ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 4)).prod (sliceProj 3)) :=
    (HasMFDerivAt.comp
      (g := fun z : ℝ × EuclideanSpace ℝ (Fin 3) => G (z.1, toSphereThree z.2))
      (f := fun w : EuclideanSpace ℝ (Fin 4) => (w 0, sliceProj 3 w)) v
      (hG'.contMDiffAt.mdifferentiableAt (by simp)).hasMFDerivAt hs).mfderiv
  rw [hd]
  have hinj : Injective (((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 4)).prod (sliceProj 3)) :
      EuclideanSpace ℝ (Fin 4) →L[ℝ] _) := fun a b hab => by
    ext i
    refine Fin.cases (congrArg Prod.fst hab) (fun j => ?_) i
    simpa [sliceProj_apply] using congrArg (fun z : ℝ × EuclideanSpace ℝ (Fin 3) => z.2 j) hab
  exact (bijective_differential hG' (by simp)).comp ⟨hinj,
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (by simp)).1 hinj⟩

/-- The exponential coordinates are positive. -/
theorem preservesOrientationAt_exp_smul (v : EuclideanSpace ℝ (Fin 4)) :
    PreservesOrientationAt (standardOrientation 4) (standardOrientation 4)
      (sphereLines fun z => Real.exp z.1 • (z.2 : EuclideanSpace ℝ (Fin 4))) v := by
  have h := fun y : EuclideanSpace ℝ (Fin 4) => contMDiffAt_sphereLines (v := y)
    (isLocalDiffeomorphAt_exp_smul _)
  refine PreservesOrientationAt.of_isPreconnected (x := 0) isPreconnected_univ
    (fun y _ => (h y).1.of_le (by simp)) (fun y _ => (h y).2) (mem_univ _) ?_ (mem_univ v)
  have he : HasFDerivAt (fun w : EuclideanSpace ℝ (Fin 4) => Real.exp (w 0))
      (Real.exp 0 • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 4)) 0 :=
    ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 4)).hasFDerivAt (x := 0)).exp
  have hS : HasFDerivAt (fun w => (toSphereThree (sliceProj 3 w)).1)
      (doubleInclusion.comp (sliceProj 3)) 0 :=
    HasFDerivAt.comp (g := fun p => (toSphereThree p).1) (0 : EuclideanSpace ℝ (Fin 4))
      (by rw [map_zero]; exact hasFDerivAt_coe_toSphereThree_zero) (sliceProj 3).hasFDerivAt
  set L := fderiv ℝ (sphereLines fun z => Real.exp z.1 • (z.2 : EuclideanSpace ℝ (Fin 4))) 0
  have hL : L = _ := (he.smul hS).fderiv
  unfold PreservesOrientationAt
  rw [show differential (𝓡 4) (𝓡 4)
    (sphereLines fun z => Real.exp z.1 • (z.2 : EuclideanSpace ℝ (Fin 4))) 0 = L from
      mfderiv_eq_fderiv]
  refine (preservesOrientation_self_iff_det_pos _ _).2 ?_
  set b := (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis
  have hval : (toSphereThree 0).1 = -EuclideanSpace.single (3 : Fin 4) 1 := by
    ext i; fin_cases i <;> simp [toSphereThree, SphereThree.mk', sqLength]
  have hLv : ∀ u, L u = u 0 • (-EuclideanSpace.single (3 : Fin 4) 1) +
      !₂[2 * u 1, 2 * u 2, 2 * u 3, 0] := fun u => by
    rw [hL]
    simp [doubleInclusion_apply, sliceProj_apply, hval, add_comm]
  have hM : LinearMap.toMatrix b b L.toLinearMap =
      !![0, 2, 0, 0; 0, 0, 2, 0; 0, 0, 0, 2; -1, 0, 0, 0] := by
    ext i j
    rw [LinearMap.toMatrix_apply]
    show b.repr (L (b j)) i = _
    rw [hLv]
    fin_cases i <;> fin_cases j <;> simp [b, EuclideanSpace.basisFun_repr]
  rw [← LinearMap.det_toMatrix b, hM, Matrix.det_succ_row_zero]
  simp [Fin.sum_univ_succ, Matrix.det_fin_three, Fin.succAbove]

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M]
  [IsManifold (𝓡 4) ∞ M] {X : M → EuclideanSpace ℝ (Fin 4)} {φ : ℝ → M → M}
  {o : ManifoldOrientation (𝓡 4) M} {Z : Set SphereThree}
  {B : Set (EuclideanSpace ℝ (Fin 4))} {Ψ : EuclideanSpace ℝ (Fin 4) → M} {κ : SphereThree → M}

/-- In time and stereographic coordinates the orbits through the section are positive. -/
theorem IsFlowBall.preservesOrientationAt_orbit (h : IsFlowBall φ Z B Ψ κ)
    (hpos : ∀ x ∈ B, PreservesOrientationAt (standardOrientation 4) o Ψ x)
    (hv : toSphereThree (sliceProj 3 v) ∉ Z) :
    PreservesOrientationAt (standardOrientation 4) o (sphereLines (orbitMap φ κ)) v := by
  -- along the line of time through `v`, back to the collar of the ball
  set p := toSphereThree (sliceProj 3 v)
  set E : ℝ → EuclideanSpace ℝ (Fin 4) := fun t => v + (t - v 0) • EuclideanSpace.single 0 1
  have hE0 : ∀ t, E t 0 = t := fun t => by simp [E]
  have hEt : ∀ t, sliceProj 3 (E t) = sliceProj 3 v := fun t => by
    simp [E, map_add, map_smul, sliceProj_single_zero]
  have hloc : ∀ y ∈ range E, IsLocalDiffeomorphAt (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓡 4) ∞
      (orbitMap φ κ) (y 0, toSphereThree (sliceProj 3 y)) := by
    rintro _ ⟨t, rfl⟩
    rw [hE0, hEt]
    exact h.isLocalDiffeomorphAt_orbit p hv t
  refine PreservesOrientationAt.of_isPreconnected (s := range E) (x := E (-(1 / 4)))
    (isPreconnected_range (by fun_prop))
    (fun y hy => (contMDiffAt_sphereLines (hloc y hy)).1.of_le (by simp))
    (fun y hy => (contMDiffAt_sphereLines (hloc y hy)).2) (mem_range_self _) ?_
    ⟨v 0, by simp [E]⟩
  set A := sphereLines fun z => Real.exp z.1 • (z.2 : EuclideanSpace ℝ (Fin 4))
  set y₀ := E (-(1 / 4))
  have hA : A y₀ = Real.exp (-(1 / 4)) • (p : EuclideanSpace ℝ (Fin 4)) := by
    simp [A, y₀, sphereLines, hE0, hEt, p]
  have hmem : A y₀ ∈ B := hA ▸ (h.smul_mem_iff p _
    ⟨inv_sqrt_two_lt_exp, Real.exp_lt_one_iff.2 (by norm_num)⟩).2 hv
  have hAs := contMDiffAt_sphereLines (G := fun z : ℝ × SphereThree =>
    Real.exp z.1 • (z.2 : EuclideanSpace ℝ (Fin 4))) (v := y₀) (isLocalDiffeomorphAt_exp_smul _)
  refine ((hpos _ hmem).comp (preservesOrientationAt_exp_smul y₀)
    ((h.isLocalDiffeomorphAt _ hmem).contMDiffAt.mdifferentiableAt (by simp))
    (hAs.1.mdifferentiableAt (by simp))).congr ?_
  have hcont : Continuous fun y : EuclideanSpace ℝ (Fin 4) => Real.exp (y 0) := by fun_prop
  have htail : Continuous fun y => toSphereThree (sliceProj 3 y) :=
    continuous_toSphereThree.comp (sliceProj 3).continuous
  filter_upwards [hcont.continuousAt.preimage_mem_nhds (Ioo_mem_nhds
      (a := (√2)⁻¹) (b := 1) (by rw [hE0]; exact inv_sqrt_two_lt_exp)
      (by rw [hE0]; exact Real.exp_lt_one_iff.2 (by norm_num))),
    htail.continuousAt.preimage_mem_nhds
      (h.isClosed.isOpen_compl.mem_nhds (show toSphereThree (sliceProj 3 y₀) ∈ Zᶜ by
        rw [hEt]; exact hv))] with y hy hy'
  simp only [comp_apply, A, sphereLines, orbitMap]
  rw [h.collar _ hy' _ hy, Real.log_exp]

/-- The section of a positive flow ball, in stereographic coordinates, is a slice. -/
theorem IsFlowBall.isFlowSlice_section (h : IsFlowBall φ Z B Ψ κ) (hφ : IsFlowOf φ X)
    (hpos : ∀ x ∈ B, PreservesOrientationAt (standardOrientation 4) o Ψ x)
    (U : Opens (EuclideanSpace ℝ (Fin 3))) (hU : ∀ x ∈ U, toSphereThree x ∉ Z) :
    IsFlowSlice o X ((standardOrientation 3).restrict U)
      (fun z : U => κ (toSphereThree z)) := by
  set γ : EuclideanSpace ℝ (Fin 3) → M := fun x => κ (toSphereThree x) with hγ
  have hγs : ∀ x ∈ U, ContMDiffAt (𝓡 3) (𝓡 4) ∞ γ x := fun x hx =>
    (h.contMDiffAt_section hφ.map_zero (hU x hx)).comp x contMDiff_toSphereThree.contMDiffAt
  refine IsFlowSlice.mk_of_exists (fun z => (hγs z z.2).comp z contMDiff_subtype_val.contMDiffAt)
    fun z => ?_
  obtain ⟨e, hez, he⟩ := exists_isPositiveTangentFrame ((standardOrientation 3).restrict U) z
  refine ⟨e, hez, he, ?_⟩
  have hvd : MDifferentiableAt (𝓡 3) (𝓡 3) (Subtype.val : U → _) z :=
    (contMDiff_subtype_val (n := ∞)).mdifferentiable (by simp) z
  show IsPositiveTangentFrame o (sliceTuple X (γ ∘ Subtype.val) e)
  rw [← IsFlowSlice.sliceTuple_comp ((hγs z z.2).mdifferentiableAt (by simp)) hvd hez]
  refine isPositiveTangentFrame_sliceTuple_of_one (o := standardOrientation 3)
    (y := z.1)
    (e := fun i => ⟨(z : EuclideanSpace ℝ (Fin 3)), EuclideanSpace.single i 1⟩) (fun _ => rfl)
    (fun i => congrArg Subtype.val (hez i))
    ⟨_, finrank_euclideanSpace_fin, fun _ => rfl, PuncturedSum.isPositiveFrame_single 3 _⟩
    (PreservesOrientationAt.isPositiveTangentFrame_map
      ((standardOrientation 3).isOrientationPreserving_restrict U z) hez he) ?_
  -- read from the differential of the time and stereographic coordinates
  set x : EuclideanSpace ℝ (Fin 3) := z.1
  set v₀ : EuclideanSpace ℝ (Fin 4) := !₂[0, x 0, x 1, x 2]
  have ht : sliceProj 3 v₀ = x := by ext i; fin_cases i <;> rfl
  have h0 : v₀ 0 = 0 := rfl
  obtain ⟨hfr, hP⟩ := h.preservesOrientationAt_orbit hpos (v := v₀) (by rw [ht]; exact hU x z.2)
  set w : Fin 4 → EuclideanSpace ℝ (Fin 4) :=
    ![EuclideanSpace.single 1 1, EuclideanSpace.single 2 1, EuclideanSpace.single 3 1,
      -EuclideanSpace.single 0 1] with hw
  have hwpos : IsPositiveFrame (euclideanOrientation 4)
      (w ∘ Fin.cast (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 4))) := by
    rw [euclideanOrientation, Basis.isPositiveFrame_orientation, Basis.det_reindex]
    have hd : (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis.det w = 1 := by
      rw [Basis.det_apply, Matrix.det_succ_row_zero]
      simp [w, Fin.sum_univ_succ, Basis.toMatrix_apply, Matrix.det_fin_three,
        Matrix.submatrix_apply, EuclideanSpace.basisFun_repr, Fin.succAbove]
      norm_num
    convert (by rw [hd]; norm_num :
      0 < (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis.det w) using 2
    funext i; simp
  have hP0 : sphereLines (orbitMap φ κ) v₀ = γ x := by
    simp [sphereLines, orbitMap, h0, ht, hφ.map_zero, hγ]
  have hd : ∀ u, differential (𝓡 4) (𝓡 4) (sphereLines (orbitMap φ κ)) v₀ u =
      u 0 • X (γ x) + differential (𝓡 3) (𝓡 4) γ x (sliceProj 3 u) := fun u => by
    have hsec := differential_flowSection hφ (g := γ) (q := x) (hγs x z.2) (u 0) (sliceProj 3 u)
    have hs := ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 4)).hasFDerivAt
      (x := v₀)).hasMFDerivAt.prodMk ((sliceProj 3).hasFDerivAt (x := v₀)).hasMFDerivAt
    have hm : MDifferentiableAt (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓡 4)
        (fun y : ℝ × EuclideanSpace ℝ (Fin 3) => φ y.1 (γ y.2)) (v₀ 0, sliceProj 3 v₀) := by
      rw [h0, ht]; exact (contMDiffAt_flowSection hφ (hγs x z.2) 0).mdifferentiableAt (by simp)
    refine (DFunLike.congr_fun (hm.hasMFDerivAt.comp v₀ hs).mfderiv u).trans ?_
    rw [← hsec]
    exact congrArg (fun q : ℝ × EuclideanSpace ℝ (Fin 3) => mfderiv (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓡 4)
      (fun y : ℝ × EuclideanSpace ℝ (Fin 3) => φ y.1 (γ y.2)) q (u 0, sliceProj 3 u))
      (Prod.ext h0 ht)
  refine ⟨γ x, finrank_euclideanSpace_fin, fun k => ?_, ?_⟩
  · refine Fin.lastCases ?_ (fun j => ?_) k
    · rw [sliceTuple_last]
    · rw [sliceTuple_castSucc]; rfl
  rw [← hP0]
  refine (congrArg (IsPositiveFrame _) (funext fun i => ?_)).mpr ((hP _).1 hwpos)
  show (sliceTuple X γ (fun i => ⟨x, EuclideanSpace.single i 1⟩)
      (Fin.cast finrank_euclideanSpace_fin i)).2 =
    differential (𝓡 4) (𝓡 4) (sphereLines (orbitMap φ κ)) v₀
      (w (Fin.cast finrank_euclideanSpace_fin i))
  generalize Fin.cast (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 4)) i = k
  rw [hd]
  refine Fin.lastCases ?_ (fun j => ?_) k
  · refine (sliceTuple_snd_last _).trans ?_
    simp [w, show Fin.last 3 = (3 : Fin 4) from rfl, sliceProj_single_zero]
    rfl
  · refine (sliceTuple_snd_castSucc _ j).trans ?_
    rw [show w j.castSucc = EuclideanSpace.single j.succ 1 by fin_cases j <;> rfl,
      sliceProj_single_succ]
    simp [(Fin.succ_ne_zero j).symm]
    rfl

end Canon.FlowHandle

end
