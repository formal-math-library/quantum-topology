/-
Surgery with coefficient `± 1 / q` along a zero-framed tube of a knot gives an integral homology
sphere; the surgery with coefficient `1` on the trefoil is not simply connected.
-/
import Canon.Lemmas.Manifold3.SurgeryGroup
import Canon.Manifold3.OrientedSurgery
import Canon.Manifold3.HomologySphere
import Canon.Lemmas.Knot.TubeLoops
import Canon.Lemmas.Manifold3.OrientedSurgeryLink
import Canon.Lemmas.Manifold3.OrientedSurgeryClosed
import Canon.Lemmas.Knot.TorusKnotTubeOrientation
import Canon.Lemmas.FundamentalGroup.Sphere
import Canon.Lemmas.Manifold.ModelTopology
import Canon.Lemmas.SingularHomology.HurewiczCovering
import Canon.Lemmas.Knot.MeridianPair
import Canon.Lemmas.Manifold.Orientation.Opens

/-!
# Homology spheres by surgery on a knot

The first homology of the result of a Dehn surgery with coefficient `p / q` on a knot of the
3-sphere, measured in a zero-framed tube, is cyclic of order `|p|`.  Here the case `p = ± 1` is
recorded for the oriented surgery `Manifold3.IsOrientedDehnSurgery`: the result is an integral
homology sphere.

## Main results

* `Manifold3.IsOrientedDehnSurgery.isIntegralHomologySphere`: an oriented surgery with
  coefficient `± 1 / q` along a zero-framed tube of a knot in a compact simply connected
  3-manifold is an integral homology sphere.
* `Manifold3.exists_isOrientedDehnSurgery_and_isIntegralHomologySphere`: such surgeries exist,
  for every integer `q`.
* `Manifold3.exists_isOrientedDehnSurgery_torusKnot_and_isIntegralHomologySphere`: the case of
  the torus knots of the 3-sphere.
* `Manifold3.IsOrientedDehnSurgery.not_simplyConnectedSpace_trefoil`,
  `Manifold3.IsOrientedDehnSurgery.isEmpty_homeomorph_sphere_trefoil`: a surgery with coefficient
  `p / q` on the trefoil, with `5` dividing `p - q`, is not simply connected, hence not
  homeomorphic to the 3-sphere; the group of the trefoil `⟨x, y | x² = y³⟩` maps to the
  permutations of five points by `x ↦ (0 1)(2 3)`, `y ↦ (1 2 4)`, and this homomorphism kills the
  slope.
* `Manifold3.exists_isOrientedDehnSurgery_trefoil_not_simplyConnectedSpace`: the surgery with
  coefficient `1` on the trefoil is an integral homology sphere that is not simply connected.
* `Manifold3.isOrientedDehnSurgery_one_zero`: the surgery with coefficient `1 / 0` gives the
  oriented manifold back.
-/

open scoped Manifold ContDiff Topology
open Set unitInterval

namespace Knot.TrefoilMeridian

/-- The permutation `(0 1)(2 3)` is not the identity. -/
theorem permX_ne_one : permX ≠ 1 := by decide

/-- The permutation `(0 1)(2 3)(1 2 4)` has order dividing five. -/
theorem permX_mul_permY_pow : (permX * permY) ^ 5 = 1 := by decide +kernel

/-- The permutation `(0 1)(2 3)(1 4 2)` has order dividing five. -/
theorem permX_mul_permY_sq_pow : (permX * permY ^ 2) ^ 5 = 1 := by decide +kernel

/-- The homomorphism of `⟨x, y | x² = y³⟩` to the permutations of five points kills the fifth
power of `x ^ i * y ^ j` when `i` is odd and `j` is prime to `3`. -/
theorem toPerm_zpow_mul_zpow_pow {i j : ℤ} (hi : Odd i) (hj : ¬ (3 : ℤ) ∣ j) :
    toPerm (PresentedGroup.of 0 ^ i * PresentedGroup.of 1 ^ j) ^ 5 = 1 := by
  rw [map_mul, map_zpow, map_zpow, toPerm_of_zero, toPerm_of_one, permX_zpow hi]
  rcases permY_zpow hj with h | h
  · rw [h, permX_mul_permY_pow]
  · rw [h, permX_mul_permY_sq_pow]

end Knot.TrefoilMeridian

namespace Manifold3

universe u

variable {Y : Type u} [TopologicalSpace Y] [T2Space Y]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y]
  {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M]

/-- **Surgery with coefficient `± 1 / q` on a knot gives an integral homology sphere.**  Let `K`
be a knot in a compact simply connected Hausdorff 3-manifold `Y`, for instance the 3-sphere, and
let `T` be a zero-framed tube of `K`.  If `M` is obtained from `Y` by oriented Dehn surgery along
`T` with coefficient `p / q`, where `p` is `1` or `-1`, then `M` is an integral homology
sphere. -/
theorem IsOrientedDehnSurgery.isIntegralHomologySphere [CompactSpace Y] [SimplyConnectedSpace Y]
    {oY : Manifold.Orientation (𝓡 3) Y} {K : Knot.Link (𝓡 3) Y 1} {T : Knot.Tube K}
    {p q : Fin 1 → ℤ} {oM : Manifold.Orientation (𝓡 3) M}
    (hs : IsOrientedDehnSurgery oY T p q oM) (hT : T.IsZeroFramed)
    (hp : p 0 = 1 ∨ p 0 = -1) : IsIntegralHomologySphere (𝓡 3) M := by
  obtain ⟨hM, -, e, h, r, s, he, hes, heo, hhs, hho, hcov, hdet, hglue⟩ := hs
  have := hM
  have hbh : ∀ i x, Function.Bijective (mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (h i) x) := fun i x =>
    SurgeryData.bijective_mfderiv_of_preservesAt (hho i x)
  have : CompactSpace M := SurgeryData.compactSpace he.isEmbedding hhs hbh hcov hdet hglue
  -- the base point, the meridian and the parallel on the boundary torus
  let y : K.complement := T.torusMap 0 (0, 0)
  let μ : Path y y := FundamentalGroup.gridLoop (T.continuous_torusMap 0)
    (T.torusMap_add_one_left 0) (T.torusMap_add_one_right 0) rfl 0 1
  let l : Path y y := FundamentalGroup.gridLoop (T.continuous_torusMap 0)
    (T.torusMap_add_one_left 0) (T.torusMap_add_one_right 0) rfl 1 0
  have hμ : ∀ t : I, (μ t : Y) = T 0 (0, Complex.exp (2 * Real.pi * t * Complex.I)) := by
    intro t
    show ((FundamentalGroup.gridLoop (T.continuous_torusMap 0) (T.torusMap_add_one_left 0)
      (T.torusMap_add_one_right 0) rfl 0 1 t : K.complement) : Y) = _
    rw [FundamentalGroup.gridLoop_apply]
    show T 0 (2 * Real.pi * ((0 : ℝ) + t * ((0 : ℤ) : ℝ)),
      Complex.exp (2 * Real.pi * (((0 : ℝ) + t * ((1 : ℤ) : ℝ) : ℝ) : ℂ) * Complex.I)) = _
    congr 2
    · simp
    · push_cast
      ring_nf
  have hl : ∀ t : I, (l t : Y) = T 0 (2 * Real.pi * t, 1) := by
    intro t
    show ((FundamentalGroup.gridLoop (T.continuous_torusMap 0) (T.torusMap_add_one_left 0)
      (T.torusMap_add_one_right 0) rfl 1 0 t : K.complement) : Y) = _
    rw [FundamentalGroup.gridLoop_apply]
    show T 0 (2 * Real.pi * ((0 : ℝ) + t * ((1 : ℤ) : ℝ)),
      Complex.exp (2 * Real.pi * (((0 : ℝ) + t * ((0 : ℤ) : ℝ) : ℝ) : ℂ) * Complex.I)) = _
    congr 2
    · simp
    · simp
  have hl0 := (T.isZeroFramed_iff_abelianization_of_eq_one l hl).1 hT
  have hsub := SurgeryData.subsingleton_abelianization he.isEmbedding hhs hbh hcov hdet hglue hp
    μ l hμ hl hl0
  -- the new manifold is connected
  have hKpc : IsPathConnected (K.complement : Set Y) := by
    rw [Knot.Tube.coe_complement_eq_compl_range K]
    exact T.isPathConnected_compl_range 0
  have : PathConnectedSpace K.complement := isPathConnected_iff_pathConnectedSpace.1 hKpc
  have hey : e y = h 0 (0, 1) := by
    have h1 := hglue 0 y 0 0 0 (by
      show T 0 (2 * Real.pi * (0 : ℝ), Complex.exp (2 * Real.pi * ((0 : ℝ) : ℂ) * Complex.I)) = _
      congr 2
      · simp
      · simp)
    rw [h1]
    congr 2
    simp
  have : ConnectedSpace M := by
    have hU : (⋃ i, range (h i)) = range (h 0) := by
      ext m
      simp only [mem_iUnion]
      exact ⟨fun ⟨i, hi⟩ => Subsingleton.elim i 0 ▸ hi, fun hm => ⟨0, hm⟩⟩
    rw [connectedSpace_iff_univ, ← hcov, hU]
    exact IsConnected.union ⟨e y, mem_range_self y, (0, 1), hey.symm⟩
      (isConnected_range he.continuous) (isConnected_range (hhs 0).continuous)
  have := ChartedSpace.pathConnectedSpace_of_modelWithCorners (𝓡 3) M
  exact ⟨by simp, inferInstance, inferInstance, inferInstance, inferInstance,
    (Hurewicz.subsingleton_homology_one_iff ULift.moduleEquiv (e y)).mpr hsub⟩

/-- **Homology spheres by surgery on a knot exist.**  Let `T` be a zero-framed tube, preserving
orientation, of a knot in a compact simply connected oriented 3-manifold `Y`, for instance the
3-sphere.  For every integer `m` there is an oriented smooth 3-manifold obtained from `Y` by
oriented Dehn surgery along `T` with coefficient `1 / m`, and it is an integral homology
sphere. -/
theorem exists_isOrientedDehnSurgery_and_isIntegralHomologySphere [CompactSpace Y]
    [SimplyConnectedSpace Y] (oY : Manifold.Orientation (𝓡 3) Y) {K : Knot.Link (𝓡 3) Y 1}
    (T : Knot.Tube K) (hT : T.IsZeroFramed) (hTo : T.PreservesOrientation oY) (m : ℤ) :
    ∃ (N : Type u) (_ : TopologicalSpace N) (_ : T2Space N)
      (_ : ChartedSpace (EuclideanSpace ℝ (Fin 3)) N) (_ : IsManifold (𝓡 3) ∞ N)
      (oN : Manifold.Orientation (𝓡 3) N),
      IsOrientedDehnSurgery oY T (fun _ => 1) (fun _ => m) oN ∧
        IsIntegralHomologySphere (𝓡 3) N := by
  have hdet : ∀ i : Fin 1, (fun _ : Fin 1 => (1 : ℤ)) i * (fun _ : Fin 1 => (1 : ℤ)) i -
      (fun _ : Fin 1 => m) i * (fun _ : Fin 1 => (0 : ℤ)) i = 1 := fun _ => by simp
  obtain ⟨oM, hs⟩ := exists_isOrientedDehnSurgery oY T hTo hdet
  exact ⟨_, inferInstance, hs.1, inferInstance, inferInstance, oM, hs,
    hs.isIntegralHomologySphere hT (Or.inl rfl)⟩

/-- **Homology spheres by surgery on a torus knot.**  For every integer `m`, the surgery with
coefficient `1 / m` on the torus knot `T(a, b)` of the 3-sphere, measured in its zero-framed
tube, the one twisted `-(a b)` times with respect to the Clifford torus, exists as an oriented
smooth 3-manifold and is an integral homology sphere. -/
theorem exists_isOrientedDehnSurgery_torusKnot_and_isIntegralHomologySphere (a b : ℤ)
    (h : Int.gcd a b = 1) (m : ℤ) :
    ∃ (N : Type) (_ : TopologicalSpace N) (_ : T2Space N)
      (_ : ChartedSpace (EuclideanSpace ℝ (Fin 3)) N) (_ : IsManifold (𝓡 3) ∞ N)
      (oN : Manifold.Orientation (𝓡 3) N),
      IsOrientedDehnSurgery (Manifold.sphereOrientation 3)
          (Knot.TorusKnotTube.tube a b h (-(a * b))) (fun _ => 1) (fun _ => m) oN ∧
        IsIntegralHomologySphere (𝓡 3) N :=
  have : SimplyConnectedSpace (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
    EuclideanSpace.simplyConnectedSpace_sphere (n := 3) (by norm_num)
  exists_isOrientedDehnSurgery_and_isIntegralHomologySphere (Manifold.sphereOrientation 3) _
    (Knot.TorusKnotTube.isZeroFramed_tube a b h)
    (Knot.TorusKnotTube.preservesOrientation_tube a b h _) m

open Knot Knot.TorusKnotTube in
/-- **Surgery on the trefoil with a non-trivial fundamental group.**  Let `N` be obtained from
the 3-sphere by oriented Dehn surgery with coefficient `p / q` on the trefoil `T(2, 3)`,
measured in its zero-framed tube, the one twisted `-6` times with respect to the Clifford torus.
If `5` divides `p - q`, as for the coefficient `1 = 1 / 1`, then `N` is not simply connected: the
permutations `(0 1)(2 3)` and `(1 2 4)` of five points give a homomorphism of the group of the
knot that kills the slope, and it extends to a non-trivial homomorphism of the fundamental group
of `N`. -/
theorem IsOrientedDehnSurgery.not_simplyConnectedSpace_trefoil {N : Type*} [TopologicalSpace N]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] [IsManifold (𝓡 3) ∞ N]
    (h : Int.gcd 2 3 = 1) {p q : Fin 1 → ℤ} {oN : Manifold.Orientation (𝓡 3) N}
    (hs : IsOrientedDehnSurgery (Manifold.sphereOrientation 3) (tube 2 3 h (-6)) p q oN)
    (h5 : (5 : ℤ) ∣ p 0 - q 0) : ¬ SimplyConnectedSpace N := by
  intro hsc
  obtain ⟨hN, -, e, hh, r, s, he, hes, heo, hhs, hho, hcov, hdet, hglue⟩ := hs
  have := hN
  have hbh : ∀ i x, Function.Bijective (mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (hh i) x) := fun i x =>
    SurgeryData.bijective_mfderiv_of_preservesAt (hho i x)
  have : SimplyConnectedSpace (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
    EuclideanSpace.simplyConnectedSpace_sphere (n := 3) (by norm_num)
  set K := torusKnot 2 3 h with hK
  set T := tube 2 3 h (-6) with hT
  have hKpc : IsPathConnected
      (K.complement : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) := by
    rw [Knot.Tube.coe_complement_eq_compl_range K]
    exact T.isPathConnected_compl_range 0
  have : PathConnectedSpace K.complement := isPathConnected_iff_pathConnectedSpace.1 hKpc
  -- the base point and the slope on the boundary torus
  let y : K.complement := T.torusMap 0 (0, 0)
  let c : Path y y := FundamentalGroup.gridLoop (T.continuous_torusMap 0)
    (T.torusMap_add_one_left 0) (T.torusMap_add_one_right 0) rfl (q 0) (p 0)
  have hc : ∀ t : I, ((c t : K.complement) : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) =
      T 0 (q 0 * (2 * Real.pi * t), Complex.exp (p 0 * (2 * Real.pi * t) * Complex.I)) := by
    intro t
    show ((FundamentalGroup.gridLoop (T.continuous_torusMap 0) (T.torusMap_add_one_left 0)
      (T.torusMap_add_one_right 0) rfl (q 0) (p 0) t : K.complement) :
        Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) = _
    rw [FundamentalGroup.gridLoop_apply]
    show T 0 (2 * Real.pi * ((0 : ℝ) + t * ((q 0 : ℤ) : ℝ)),
      Complex.exp (2 * Real.pi * (((0 : ℝ) + t * ((p 0 : ℤ) : ℝ) : ℝ) : ℂ) * Complex.I)) = _
    congr 2
    · ring
    · push_cast
      ring_nf
  -- the knot group in the presentation of the trefoil
  let Φ : K.complement ≃ₜ ↥(Set.range (K 0))ᶜ :=
    Homeomorph.setCongr (Knot.Tube.coe_complement_eq_compl_range K)
  have hx : torusPlane 2 3 h (0, 0) = Φ y := by
    apply Subtype.ext
    apply Subtype.ext
    rw [coe_torusPlane]
    show _ = tubeFun 2 3 (-6) (2 * Real.pi * (0 : ℝ),
      Complex.exp (2 * Real.pi * ((0 : ℝ) : ℂ) * Complex.I))
    rw [tubeFun_eq_tubeFun_zero 2 3 (-6)]
    simp
  let g₁ : Path (Φ y) (Φ y) := FundamentalGroup.gridLoop (continuous_torusPlane 2 3 h)
    (torusPlane_add_one_left 2 3 h) (torusPlane_add_one_right 2 3 h) hx 1 0
  let g₂ : Path (Φ y) (Φ y) := FundamentalGroup.gridLoop (continuous_torusPlane 2 3 h)
    (torusPlane_add_one_left 2 3 h) (torusPlane_add_one_right 2 3 h) hx 0 1
  obtain ⟨Θ, hΘL, i, j, hi, hj, hΘM⟩ := exists_mulEquiv_presentedGroup_meridian_two_three h
    g₁ g₂
    (fun s => by
      show (((FundamentalGroup.gridLoop (continuous_torusPlane 2 3 h)
        (torusPlane_add_one_left 2 3 h) (torusPlane_add_one_right 2 3 h) hx 1 0 s :
          ↥(Set.range (torusKnot 2 3 h 0))ᶜ) : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
            EuclideanSpace ℝ (Fin 4)) = _
      rw [FundamentalGroup.gridLoop_apply, coe_torusPlane]
      simp)
    (fun s => by
      show (((FundamentalGroup.gridLoop (continuous_torusPlane 2 3 h)
        (torusPlane_add_one_left 2 3 h) (torusPlane_add_one_right 2 3 h) hx 0 1 s :
          ↥(Set.range (torusKnot 2 3 h 0))ᶜ) : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
            EuclideanSpace ℝ (Fin 4)) = _
      rw [FundamentalGroup.gridLoop_apply, coe_torusPlane]
      simp)
  -- the slope is the `(q, p - 6 q)` curve of the untwisted torus
  have hcΦ : c.map Φ.continuous = FundamentalGroup.gridLoop (continuous_torusPlane 2 3 h)
      (torusPlane_add_one_left 2 3 h) (torusPlane_add_one_right 2 3 h) hx (q 0)
        (p 0 - 6 * q 0) := by
    refine Path.ext (funext fun t => ?_)
    rw [FundamentalGroup.gridLoop_apply]
    apply Subtype.ext
    apply Subtype.ext
    rw [coe_torusPlane]
    show (((c t : K.complement) : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
      EuclideanSpace ℝ (Fin 4)) = _
    rw [hc t]
    show tubeFun 2 3 (-6) _ = _
    rw [tubeFun_eq_tubeFun_zero 2 3 (-6), ← Complex.exp_add]
    congr 2
    · simp only [zero_add]
      ring
    · simp only [zero_add]
      congr 1
      push_cast
      ring
  let E : FundamentalGroup K.complement y ≃* FundamentalGroup ↥(Set.range (K 0))ᶜ (Φ y) :=
    MulEquiv.ofBijective (FundamentalGroup.map (Φ : C(K.complement, ↥(Set.range (K 0))ᶜ)) y)
      (FundamentalGroup.map_homeomorph_bijective Φ y)
  let ρ : FundamentalGroup K.complement y →* Equiv.Perm (Fin 5) :=
    (Knot.TrefoilMeridian.toPerm.comp Θ.toMonoidHom).comp E.toMonoidHom
  have hEc : E (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk c)) =
      FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (c.map Φ.continuous)) := rfl
  have hρ : ρ (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk c)) = 1 := by
    obtain ⟨d, hd⟩ := h5
    have h6 : p 0 - 6 * q 0 = 5 * (d - q 0) := by linarith
    show Knot.TrefoilMeridian.toPerm
      (Θ (E (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk c)))) = 1
    rw [hEc, hcΦ, FundamentalGroup.gridLoop_eq_zpow_mul_zpow, map_mul, map_zpow, map_zpow, hΘL,
      hΘM, map_mul, map_zpow, map_zpow, map_pow, Knot.TrefoilMeridian.toPerm_of_zero,
      Knot.TrefoilMeridian.permX_sq, one_zpow, one_mul, h6, zpow_mul, zpow_ofNat]
    rw [Knot.TrefoilMeridian.toPerm_zpow_mul_zpow_pow hi hj, one_zpow]
  obtain ⟨ψ, hψ⟩ := SurgeryData.exists_monoidHom_comp_map_eq he.isEmbedding hhs hbh hcov hdet
    hglue c hc ρ hρ
  -- the extension is not trivial
  have h8 := DFunLike.congr_fun hψ (E.symm (Θ.symm (PresentedGroup.of 0)))
  have h9 : ρ (E.symm (Θ.symm (PresentedGroup.of 0))) = Knot.TrefoilMeridian.permX := by
    show Knot.TrefoilMeridian.toPerm (Θ (E (E.symm (Θ.symm (PresentedGroup.of 0))))) = _
    rw [MulEquiv.apply_symm_apply, MulEquiv.apply_symm_apply,
      Knot.TrefoilMeridian.toPerm_of_zero]
  rw [h9, MonoidHom.comp_apply, Subsingleton.elim (FundamentalGroup.map _ _ _) 1, map_one] at h8
  exact Knot.TrefoilMeridian.permX_ne_one h8.symm

/-- **Surgery on the trefoil that is not the 3-sphere.**  A 3-manifold obtained from the 3-sphere
by oriented Dehn surgery with coefficient `p / q` on the trefoil `T(2, 3)`, measured in its
zero-framed tube, is not homeomorphic to the 3-sphere when `5` divides `p - q`: it is not simply
connected. -/
theorem IsOrientedDehnSurgery.isEmpty_homeomorph_sphere_trefoil {N : Type*} [TopologicalSpace N]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] [IsManifold (𝓡 3) ∞ N]
    (h : Int.gcd 2 3 = 1) {p q : Fin 1 → ℤ} {oN : Manifold.Orientation (𝓡 3) N}
    (hs : IsOrientedDehnSurgery (Manifold.sphereOrientation 3)
      (Knot.TorusKnotTube.tube 2 3 h (-6)) p q oN)
    (h5 : (5 : ℤ) ∣ p 0 - q 0) :
    IsEmpty (N ≃ₜ Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
  ⟨fun f =>
    have : SimplyConnectedSpace (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
      EuclideanSpace.simplyConnectedSpace_sphere (n := 3) (by norm_num)
    hs.not_simplyConnectedSpace_trefoil h h5 f.toHomotopyEquiv.simplyConnectedSpace⟩

/-- **A homology sphere that is not the 3-sphere.**  The surgery with coefficient `1` on the
trefoil `T(2, 3)` of the 3-sphere, measured in its zero-framed tube, the one twisted `-6` times
with respect to the Clifford torus, exists as an oriented smooth 3-manifold.  It is an integral
homology sphere, it is not simply connected, and so it is not homeomorphic to the 3-sphere. -/
theorem exists_isOrientedDehnSurgery_trefoil_not_simplyConnectedSpace (h : Int.gcd 2 3 = 1) :
    ∃ (N : Type) (_ : TopologicalSpace N) (_ : T2Space N)
      (_ : ChartedSpace (EuclideanSpace ℝ (Fin 3)) N) (_ : IsManifold (𝓡 3) ∞ N)
      (oN : Manifold.Orientation (𝓡 3) N),
      IsOrientedDehnSurgery (Manifold.sphereOrientation 3)
          (Knot.TorusKnotTube.tube 2 3 h (-6)) (fun _ => 1) (fun _ => 1) oN ∧
        IsIntegralHomologySphere (𝓡 3) N ∧ ¬ SimplyConnectedSpace N ∧
          IsEmpty (N ≃ₜ Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) := by
  obtain ⟨N, _, _, _, _, oN, hs, hH⟩ :=
    exists_isOrientedDehnSurgery_torusKnot_and_isIntegralHomologySphere 2 3 h 1
  have hs' : IsOrientedDehnSurgery (Manifold.sphereOrientation 3)
      (Knot.TorusKnotTube.tube 2 3 h (-6)) (fun _ => 1) (fun _ => 1) oN := hs
  have h5 : (5 : ℤ) ∣ (fun _ : Fin 1 => (1 : ℤ)) 0 - (fun _ : Fin 1 => (1 : ℤ)) 0 := by simp
  exact ⟨N, inferInstance, inferInstance, inferInstance, inferInstance, oN, hs', hH,
    hs'.not_simplyConnectedSpace_trefoil h h5, hs'.isEmpty_homeomorph_sphere_trefoil h h5⟩

/-- **The trivial surgery.**  Oriented Dehn surgery with coefficient `1 / 0` along every
component gives the oriented manifold back, for every link and every tube that preserves the
orientation: the new solid tori are the old ones. -/
theorem isOrientedDehnSurgery_one_zero (oY : Manifold.Orientation (𝓡 3) Y) {n : ℕ}
    {L : Knot.Link (𝓡 3) Y n} (T : Knot.Tube L) (hT : T.PreservesOrientation oY) :
    IsOrientedDehnSurgery oY T (fun _ => 1) (fun _ => 0) oY := by
  refine ⟨inferInstance, hT, Subtype.val, fun i => T i, fun _ => 0, fun _ => 1,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact L.complement.isOpen.isOpenEmbedding_subtypeVal
  · exact contMDiff_subtype_val
  · exact ⟨oY.restrictOpens L.complement, Manifold.Orientation.restrictOpens_preserves oY _,
      Manifold.Orientation.restrictOpens_preserves oY _⟩
  · exact fun i => T.contMDiff_self i
  · exact hT
  · ext y
    simp only [Set.mem_union, Set.mem_range, Set.mem_iUnion, Set.mem_univ, iff_true]
    by_cases hy : y ∈ L.complement
    · exact Or.inl ⟨⟨y, hy⟩, rfl⟩
    · right
      rw [Knot.Link.mem_complement] at hy
      push Not at hy
      obtain ⟨i, t, ht⟩ := hy
      exact ⟨i, (t, 0), by rw [T.core]; exact ht⟩
  · intro i; simp
  · intro i y t u θ hy
    rw [hy]
    simp

end Manifold3
