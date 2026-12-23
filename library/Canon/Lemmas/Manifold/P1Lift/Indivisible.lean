/-
The degree-four class of the plane bundles is not divisible on the suspension of the three-sphere.
-/
import Canon.Lemmas.ComparisonTheorems.FramingNumber.ProjectivePlane
import Canon.Lemmas.FiniteGauge.CylinderPhase
import Canon.Lemmas.Manifold.P1Lift.Classifier
import Canon.Lemmas.Manifold.P1Lift.HopfFrames
import Canon.Lemmas.Manifold.P1Lift.PlaneFibration
import Canon.Lemmas.Manifold.P1Lift.ProjectiveClass
import Canon.Lemmas.Manifold.P1Lift.QuaternionCycle
import Canon.Lemmas.Manifold.SphereFundamentalCycleUnique
import Canon.Lemmas.OpenCochains.QuotientTransfer
import Canon.Lemmas.SingularHomology.SphereHomology
import Canon.Lemmas.Topology.HomotopyFiberProjection

/-!
# An indivisible class on the suspension of the three-sphere

Let `p` be a map from the oriented planes to a space with a class `ι` of degree four whose pullback
is the first Pontryagin class.  A lift of the framed planes to the homotopy fibre of `p` assigns a
path to each framed plane.  Over the unit quaternions these paths form a map on the suspension of
the three-sphere.  The pullback of `ι` along this map has the value one on a cycle: the cycle is a
complex projective plane, on which the first Pontryagin class of the planes of the complex lines is
the square of the generator.

## Main results

* `Manifold.P1Fibre.linearCombination_pathMap`: the value on the cycle.
* `Manifold.P1Fibre.exists_indivisible`: the pullback is not divisible.
-/

open AlgebraicTopology Bundle ContinuousMap.HomotopyFiberOver Kirby Metric Set TopCat
open CategoryTheory Simplicial
open scoped Quaternion unitInterval

noncomputable section

namespace Manifold.P1Fibre

/-! ### Chains -/

section Chains

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]

/-- A cocycle vanishes on the boundaries. -/
theorem linearCombination_boundary {n : ℕ} (φ : singularCocyclesB ℤ X ℤ n)
    (c : singularChain X (n + 1)) :
    Finsupp.linearCombination ℤ φ.1 (singularChainBoundary X (n + 1) c) = 0 := by
  rw [← linearCombination_singularCoboundary_eq (R := ℤ), mem_singularCocycles_iff.1 φ.2]
  exact linearCombination_zero_cochain c

/-- The value of a cocycle on the prism over a boundary. -/
theorem linearCombination_prismOperator_boundary (H : C(I × X, Y)) {n : ℕ}
    (φ : singularCocyclesB ℤ Y ℤ (n + 1)) (c : singularChain X (n + 1)) :
    Finsupp.linearCombination ℤ φ.1 (prismOperator H n (singularChainBoundary X (n + 1) c)) =
      Finsupp.linearCombination ℤ φ.1 (singularChainPush (n + 1) (homotopySlice H 1) c) -
        Finsupp.linearCombination ℤ φ.1 (singularChainPush (n + 1) (homotopySlice H 0) c) := by
  have h := linearCombination_boundary φ (prismOperator H (n + 1) c)
  rw [singularChainBoundary_prismOperator_succ, map_sub, map_sub, sub_eq_zero] at h
  exact h.symm

/-- A constant map kills a chain of dimension four when it kills its boundary. -/
theorem singularChainPush_const_eq_zero (y : Y) {c : singularChain X 4}
    (h : singularChainPush 3 (ContinuousMap.const X y) (singularChainBoundary X 4 c) = 0) :
    singularChainPush 4 (ContinuousMap.const X y) c = 0 := by
  have h1 := singularChainPush_const_of_cycle y
    ((singularChainBoundary_singularChainPush 4 (ContinuousMap.const X y) c).trans h)
  rwa [← singularChainPush_comp] at h1

end Chains

/-! ### The cone as a ball -/

/-- The first column of the matrix of a quaternion other than zero is not zero. -/
theorem firstColumn_ne_zero {x : ℍ[ℝ]} (hx : x ≠ 0) :
    Quaternion.toMatrix x 0 0 ≠ 0 ∨ Quaternion.toMatrix x 1 0 ≠ 0 := by
  by_contra! h
  refine hx (Quaternion.ext x 0 ?_ ?_ ?_ ?_)
  · simpa [Quaternion.toMatrix_apply] using congrArg Complex.re h.1
  · simpa [Quaternion.toMatrix_apply] using congrArg Complex.im h.1
  · simpa [Quaternion.toMatrix_apply] using congrArg Complex.re h.2
  · simpa [Quaternion.toMatrix_apply] using congrArg Complex.im h.2

/-- The vector of a point of the cone over the unit quaternions, as a function of a quaternion. -/
def ballVector : C(ℍ[ℝ], {v : Fin 3 → ℂ // v ≠ 0}) where
  toFun x := ⟨![Quaternion.toMatrix x 0 0, Quaternion.toMatrix x 1 0, (max 0 (1 - ‖x‖) : ℝ)],
    fun h => by
      by_cases hx : x = 0
      · subst hx
        simpa using congrFun h 2
      · exact (firstColumn_ne_zero hx).elim (fun h0 => h0 (congrFun h 0))
          fun h1 => h1 (congrFun h 1)⟩
  continuous_toFun := by
    have h (i : Fin 2) : Continuous fun x : ℍ[ℝ] => Quaternion.toMatrix x i 0 :=
      Quaternion.toMatrixCLM.continuous.matrix_elem i 0
    refine (continuous_pi fun i => ?_).subtype_mk _
    fin_cases i
    · exact h 0
    · exact h 1
    · exact Complex.continuous_ofReal.comp
        (continuous_const.max (continuous_const.sub continuous_norm))

theorem coneVector_eq (x : I × sphere (0 : ℍ[ℝ]) 1) :
    coneVector x = ballVector ((x.1 : ℝ) • (x.2 : ℍ[ℝ])) := by
  have hn : ‖(x.1 : ℝ) • (x.2 : ℍ[ℝ])‖ = x.1 := by
    rw [norm_smul, norm_eq_of_mem_sphere, mul_one, Real.norm_of_nonneg x.1.2.1]
  refine Subtype.ext (funext fun i => ?_)
  fin_cases i
  · simp [coneVector, ballVector]
  · simp [coneVector, ballVector]
  · simp [coneVector, ballVector, hn, x.1.2.2]

theorem coneVector_zero (q : sphere (0 : ℍ[ℝ]) 1) : coneVector (0, q) = ⟨_, apex_ne_zero⟩ :=
  Subtype.ext (by simp [coneVector])

/-- The coefficients of the section on the ball. -/
def ballCoefficients : C(ℍ[ℝ], Fin 2 → ℂ) :=
  ⟨fun x => coefficients (ballVector x), by
    have hv (i : Fin 3) : Continuous fun x => (ballVector x).1 i :=
      (continuous_apply i).comp (continuous_subtype_val.comp ballVector.continuous)
    have hC {f g : ℍ[ℝ] → ℝ} (hf : Continuous f) (hg : Continuous g) :
        Continuous fun x => (⟨f x, g x⟩ : ℂ) :=
      Complex.equivRealProdCLM.symm.continuous.comp (hf.prodMk hg)
    refine continuous_pi fun i => ?_
    fin_cases i
    · exact hC (Complex.continuous_re.comp (hv 0)) (Complex.continuous_re.comp (hv 1))
    · exact hC (Complex.continuous_im.comp (hv 0)).neg (Complex.continuous_im.comp (hv 1)).neg⟩

theorem quaternionCone_eq (x : I × sphere (0 : ℍ[ℝ]) 1) :
    quaternionCone x = ballCoefficients ((x.1 : ℝ) • (x.2 : ℍ[ℝ])) := by
  refine funext fun i => ?_
  fin_cases i <;> apply Complex.ext <;>
    simp [quaternionCone, ballCoefficients, coefficients, ballVector, Quaternion.toMatrix_apply]

theorem mapsTo_ballCoefficients : MapsTo ballCoefficients {0}ᶜ {0}ᶜ := fun _ hx =>
  coefficients_ne_zero (firstColumn_ne_zero hx)

theorem mapsTo_ballVector : MapsTo (fun x => ProjectivePlane.mk (ballVector x)) {0}ᶜ offPoint :=
  fun _ hx => mk_mem_offPoint.2 (firstColumn_ne_zero hx)

theorem equatorLine_mem_offPoint (x : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
    equatorLine x ∈ offPoint := by
  have h := equatorLine_notMem_affine x
  obtain ⟨v, hv⟩ := ProjectivePlane.surjective_mk (equatorLine x)
  rw [← hv, ProjectivePlane.mk_mem_affine, not_not] at h
  rw [← hv, mk_mem_offPoint]
  by_contra! h'
  exact v.2 (funext fun i => by fin_cases i; exacts [h'.1, h'.2, h])

/-! ### The value -/

variable {K : Type} [TopologicalSpace K] {ι : singularCohomologyB ℤ K ℤ 4}
  {p : C(infiniteOrientedGrassmannian 3, K)} {k₀ : K}

/-- The paths of the points of the homotopy fibre. -/
def pathMap (p : C(infiniteOrientedGrassmannian 3, K)) (k₀ : K) :
    C(I × p.HomotopyFiberOver k₀, K) :=
  ⟨fun q => q.2.1.1 q.1, by fun_prop⟩

theorem linearCombination_pathMap (hp : RepresentsPontryagin ι p)
    {Θ : C(FramedPlane, p.HomotopyFiberOver k₀)} (hΘ : (proj p k₀).comp Θ = plane)
    {φ : singularCocyclesB ℤ K ℤ 4} (hφ : Submodule.Quotient.mk φ = ι)
    {z : singularChain (sphere (0 : ℍ[ℝ]) 1) 3} (hz : singularChainBoundary _ 3 z = 0)
    (hz0 : ∀ (S : Type) [TopologicalSpace S] (s : S),
      singularChainPush 3 (ContinuousMap.const _ s) z = 0)
    (hz1 : ∃ h : singularChainBoundary _ 4 (prismOperator quaternionCone 3 z) ∈
      singularChainsIn (Fin 2 → ℂ) {0}ᶜ 3, relativeCohomology.evalChain ℤ ℤ
        (prismOperator quaternionCone 3 z) h (relativeCohomology.complexGenerator 2) = 1) :
    Finsupp.linearCombination ℤ φ.1 (prismOperator (pathMap p k₀) 3
      (singularChainPush 3 (Θ.comp (homotopySlice coneFrame 0)) z)) = 1 := by
  have hQ : ∀ c : singularChain (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) 3,
      singularChainBoundary _ 3 c = 0 → ∃ b, singularChainBoundary _ 4 b = c := fun c hc =>
    exists_boundary_eq_of_subsingleton_homology 2
      (subsingleton_singularHomology_sphere (by decide) (by decide)) hc
  obtain ⟨u, hu⟩ := hQ (singularChainPush 3 hopfQuaternion z) (by
    rw [singularChainBoundary_singularChainPush, hz, map_zero])
  let G : C(I × sphere (0 : ℍ[ℝ]) 1, ProjectivePlane) :=
    ⟨fun x => .mk (coneVector x), ProjectivePlane.continuous_mk.comp coneVector.continuous⟩
  let w := singularChainPush 4 equatorFrame u - prismOperator coneFrame 3 z
  have hNη : homotopySlice coneFrame 1 = equatorFrame.comp hopfQuaternion :=
    ContinuousMap.ext coneFrame_one
  have hw : singularChainBoundary _ 4 w = singularChainPush 3 (homotopySlice coneFrame 0) z := by
    have h1 := singularChainBoundary_prismOperator_succ coneFrame 2 z
    have h2 := singularChainBoundary_singularChainPush 4 equatorFrame u
    rw [hz, map_zero, sub_zero] at h1
    rw [map_sub, h1, h2]
    change singularChainPush 3 equatorFrame (singularChainBoundary _ 4 u) - _ = _
    rw [hu, hNη, singularChainPush_comp, sub_sub_cancel]
  have hΘw : singularChainBoundary _ 4 (singularChainPush 4 Θ w) =
      singularChainPush 3 (Θ.comp (homotopySlice coneFrame 0)) z := by
    rw [singularChainPush_comp, ← hw]
    exact singularChainBoundary_singularChainPush 4 Θ w
  rw [← hΘw, linearCombination_prismOperator_boundary]
  -- the paths start at one point
  have h0 : homotopySlice (pathMap p k₀) 0 = ContinuousMap.const _ k₀ :=
    ContinuousMap.ext fun y => y.2.1
  have e0 : singularChainPush 4 (ContinuousMap.const _ k₀) (singularChainPush 4 Θ w) = 0 := by
    refine singularChainPush_const_eq_zero k₀ ?_
    rw [hΘw, ← singularChainPush_comp]
    exact hz0 K k₀
  rw [h0, e0, map_zero, sub_zero]
  -- the paths end at the images of the planes
  let w' := singularChainPush 4 equatorLine u - prismOperator G 3 z
  have e1 : singularChainPush 4 (homotopySlice (pathMap p k₀) 1) (singularChainPush 4 Θ w) =
      singularChainPush 4 (p.comp lines) w' := by
    have h1 : homotopySlice (pathMap p k₀) 1 = p.comp (proj p k₀) :=
      ContinuousMap.ext fun y => y.2.2
    have hN' : plane.comp equatorFrame = lines.comp equatorLine :=
      ContinuousMap.ext plane_equatorFrame
    have hT' : plane.comp coneFrame = lines.comp G := ContinuousMap.ext plane_coneFrame
    have h2 : singularChainPush 4 plane w = singularChainPush 4 lines w' := by
      rw [map_sub, map_sub, ← singularChainPush_comp, ← singularChainPush_comp,
        ← prismOperator_comp, ← prismOperator_comp, hN', hT']
    rw [h1, ← singularChainPush_comp, ContinuousMap.comp_assoc, hΘ, singularChainPush_comp, h2,
      singularChainPush_comp]
  have hw' : singularChainBoundary _ 4 w' = 0 := by
    have h1 := singularChainBoundary_prismOperator_succ G 2 z
    have h2 := singularChainBoundary_singularChainPush 4 equatorLine u
    have hMη : homotopySlice G 1 = equatorLine.comp hopfQuaternion :=
      ContinuousMap.ext fun q => (equatorLine_hopfQuaternion q).symm
    have hG0 : homotopySlice G 0 = ContinuousMap.const _ (.mk ⟨_, apex_ne_zero⟩) :=
      ContinuousMap.ext fun q => congrArg ProjectivePlane.mk (coneVector_zero q)
    rw [hz, map_zero, sub_zero] at h1
    rw [map_sub, h1, h2]
    change singularChainPush 3 equatorLine (singularChainBoundary _ 4 u) - _ = _
    rw [hu, hMη, singularChainPush_comp, sub_sub_cancel, hG0]
    exact hz0 _ _
  rw [e1]
  -- the value of the first Pontryagin class
  have : Nonempty ProjectivePlane := ⟨.mk ⟨_, apex_ne_zero⟩⟩
  obtain ⟨e, he, hG⟩ := exists_relative_pontryaginClass (hp ProjectivePlane lines)
  let g : C(ℍ[ℝ], ProjectivePlane) :=
    ⟨fun x => .mk (ballVector x), ProjectivePlane.continuous_mk.comp ballVector.continuous⟩
  have hge := hG g mapsTo_ballVector ballVector (fun _ => rfl) ballCoefficients
    mapsTo_ballCoefficients fun _ => rfl
  -- the ball as a chain
  let μ : C(I × sphere (0 : ℍ[ℝ]) 1, ℍ[ℝ]) := ⟨fun x => (x.1 : ℝ) • (x.2 : ℍ[ℝ]), by fun_prop⟩
  let x := prismOperator μ 3 z
  have hx : singularChainBoundary _ 4 x ∈ singularChainsIn ℍ[ℝ] {0}ᶜ 3 := by
    have h0 : homotopySlice μ 0 = ContinuousMap.const _ 0 :=
      ContinuousMap.ext fun q => zero_smul ℝ (q : ℍ[ℝ])
    have h1 := singularChainBoundary_prismOperator_succ μ 2 z
    rw [hz, map_zero, sub_zero, h0, hz0, sub_zero] at h1
    refine h1 ▸ singularChainPush_mem_singularChainsIn_of_forall 3 _ (fun q => ?_) z
    exact (one_smul ℝ (q : ℍ[ℝ])).trans_ne (ne_zero_of_mem_unit_sphere q)
  have hgx : singularChainPush 4 g x = prismOperator G 3 z := by
    rw [← prismOperator_comp, show g.comp μ = G from
      ContinuousMap.ext fun q => congrArg ProjectivePlane.mk (coneVector_eq q).symm]
  have hκx : singularChainPush 4 ballCoefficients x = prismOperator quaternionCone 3 z := by
    rw [← prismOperator_comp, show ballCoefficients.comp μ = quaternionCone from
      ContinuousMap.ext fun q => (quaternionCone_eq q).symm]
  obtain ⟨h1, hz1⟩ := hz1
  obtain ⟨ψ, rfl⟩ := Submodule.Quotient.mk_surjective _ e
  have hψ : Finsupp.linearCombination ℤ ψ.1 (prismOperator G 3 z) = 1 := by
    rw [← hz1, ← hgx]
    have h2 := OpenCochains.evalChain_map_eq mapsTo_ballVector (f := g) (Submodule.Quotient.mk ψ) hx
    have h3 := OpenCochains.evalChain_map_eq mapsTo_ballCoefficients
      (relativeCohomology.complexGenerator 2) hx
    rw [hge] at h2
    have h4 := h2.symm.trans h3
    simp only [hκx] at h4
    exact h4
  have hψ' : Finsupp.linearCombination ℤ ψ.1 w' = -1 := by
    rw [map_sub, hψ, linearCombination_eq_zero_of_mem_relativeCochains ψ.2.1
      (singularChainPush_mem_singularChainsIn_of_forall 4 equatorLine equatorLine_mem_offPoint u),
      zero_sub]
  have h4 := ComparisonTheorems.FramingNumber.linearCombination_eq_evalChain
    (φ := -singularCocycleMap ℤ ℤ 4 (p.comp lines) φ)
    (c := Submodule.Quotient.mk ψ) (by rw [he, ← hφ]; rfl) hw'
  rw [relativeCohomology.evalChain_mk, hψ'] at h4
  rw [linearCombination_singularChainPush]
  exact neg_injective ((linearCombination_neg_cochain _ w').symm.trans h4)

/-! ### The suspension -/

/-- The suspension of the unit quaternions. -/
abbrev Suspended : Type := {x : I × ℍ[ℝ] // ‖x.2‖ = x.1 * (1 - x.1)}

/-- The point of the suspension at a time. -/
def suspend : C(I × sphere (0 : ℍ[ℝ]) 1, Suspended) where
  toFun x := ⟨(x.1, ((x.1 : ℝ) * (1 - x.1)) • (x.2 : ℍ[ℝ])), by
    rw [norm_smul, norm_eq_of_mem_sphere, mul_one, Real.norm_of_nonneg
      (mul_nonneg x.1.2.1 (sub_nonneg.2 x.1.2.2))]⟩
  continuous_toFun := by
    refine Continuous.subtype_mk ?_ _
    fun_prop

/-- The value of a pulled back class that is divisible. -/
theorem isUnit_of_map_eq_smul {S : Type} [TopologicalSpace S] (v : C(S, K))
    {φ : singularCocyclesB ℤ K ℤ 4} {z : singularChain S 4} (hz : singularChainBoundary S 4 z = 0)
    (h1 : Finsupp.linearCombination ℤ φ.1 (singularChainPush 4 v z) = 1) {k : ℤ}
    {a : singularCohomologyB ℤ S ℤ 4}
    (h : singularCohomologyB.map ℤ ℤ 4 v (Submodule.Quotient.mk φ) = k • a) : IsUnit k := by
  obtain ⟨α, rfl⟩ := Submodule.Quotient.mk_surjective _ a
  have h2 : Submodule.Quotient.mk (singularCocycleMap ℤ ℤ 4 v φ) =
      (Submodule.Quotient.mk (k • α) : singularCohomologyB ℤ S ℤ 4) := h
  obtain ⟨η, hη⟩ := mem_singularCoboundaries_succ_iff.1 (singularCohomologyB.mk_eq_mk_iff.1 h2)
  have h3 : Finsupp.linearCombination ℤ (singularCocycleMap ℤ ℤ 4 v φ).1 z =
      Finsupp.linearCombination ℤ (k • α.1) z := by
    rw [← sub_eq_zero, ← linearCombination_sub_cochain]
    refine (congrArg (fun θ => Finsupp.linearCombination ℤ θ z) hη).symm.trans ?_
    rw [linearCombination_singularCoboundary_eq, hz, map_zero]
  rw [linearCombination_smul_cochain] at h3
  rw [linearCombination_singularChainPush] at h1
  exact IsUnit.of_mul_eq_one _ (h3.symm.trans h1)

open Classical in
/-- The direction of a point of the suspension. -/
def direction (y : Suspended) : sphere (0 : ℍ[ℝ]) 1 :=
  if h : y.1.2 = 0 then 1 else ⟨‖y.1.2‖⁻¹ • y.1.2, by
    rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm,
      inv_mul_cancel₀ (norm_ne_zero_iff.2 h)]⟩

/-- A point of the suspension is given by its time and its direction. -/
theorem suspend_direction (y : Suspended) : suspend (y.1.1, direction y) = y := by
  refine Subtype.ext (Prod.ext rfl ?_)
  change ((y.1.1 : ℝ) * (1 - y.1.1)) • (direction y : ℍ[ℝ]) = y.1.2
  rw [← y.2]
  by_cases h : y.1.2 = 0
  · rw [h, norm_zero, zero_smul]
  · rw [direction, dif_neg h]
    exact smul_inv_smul₀ (norm_ne_zero_iff.2 h) _

/-- The points of the suspension away from the two ends. -/
def betweenEnds : Set Suspended := {y | y.1.1 ≠ 0 ∧ y.1.1 ≠ 1}

/-- The direction is continuous away from the two ends. -/
theorem continuousOn_direction : ContinuousOn direction betweenEnds := by
  have h0 : ∀ y ∈ betweenEnds, y.1.2 ≠ 0 := fun y hy h => by
    have h1 := y.2
    rw [h, norm_zero, eq_comm, mul_eq_zero, sub_eq_zero] at h1
    exact h1.elim (fun h2 => hy.1 (Subtype.ext h2)) fun h2 => hy.2 (Subtype.ext h2.symm)
  rw [continuousOn_iff_continuous_domRestrict, continuous_induced_rng]
  have hc : Continuous fun y : betweenEnds => y.1.1.2 :=
    continuous_snd.comp (continuous_subtype_val.comp continuous_subtype_val)
  refine ((hc.norm.inv₀ fun y => norm_ne_zero_iff.2 (h0 y.1 y.2)).smul hc).congr fun y => ?_
  change _ = (direction y.1 : ℍ[ℝ])
  rw [direction, dif_neg (h0 y.1 y.2)]
  rfl

/-- **An indivisible class.** -/
theorem exists_indivisible (hp : RepresentsPontryagin ι p)
    {Θ : C(FramedPlane, p.HomotopyFiberOver k₀)} (hΘ : (proj p k₀).comp Θ = plane) :
    ∃ (Y : Type) (_ : TopologicalSpace Y) (h : C(Y, I)) (g : Y → sphere (0 : ℍ[ℝ]) 1) (v : C(Y, K)),
      ContinuousOn g {y | h y ≠ 0 ∧ h y ≠ 1} ∧
      (∀ y, v y = (Θ (coneFrame (0, g y))).1.1 (h y)) ∧
      ∀ (k : ℤ) (a : singularCohomologyB ℤ Y ℤ 4),
        singularCohomologyB.map ℤ ℤ 4 v ι = k • a → IsUnit k := by
  have hq : Topology.IsQuotientMap suspend :=
    suspend.continuous.isClosedMap.isQuotientMap suspend.continuous fun y =>
      ⟨_, suspend_direction y⟩
  let F : C(I × sphere (0 : ℍ[ℝ]) 1, K) := (pathMap p k₀).comp
    ((ContinuousMap.id I).prodMap (Θ.comp (homotopySlice coneFrame 0)))
  have hF0 (q) : F (0, q) = k₀ := (Θ (coneFrame (0, q))).2.1
  have hF1 (q) : F (1, q) = p (lines (.mk ⟨_, apex_ne_zero⟩)) := by
    refine (Θ (coneFrame (0, q))).2.2.trans (congrArg p ?_)
    rw [← coneVector_zero q]
    exact (congrArg (fun f => f (coneFrame (0, q))) hΘ).trans (plane_coneFrame _)
  have hF : Function.FactorsThrough F suspend := by
    rintro ⟨t, q⟩ ⟨t', q'⟩ h
    obtain rfl : t = t' := congrArg (fun y : Suspended => y.1.1) h
    by_cases h0 : t = 0
    · rw [h0, hF0, hF0]
    by_cases h1 : t = 1
    · rw [h1, hF1, hF1]
    have h2 : ((t : ℝ) * (1 - t)) • (q : ℍ[ℝ]) = ((t : ℝ) * (1 - t)) • (q' : ℍ[ℝ]) :=
      congrArg (fun y : Suspended => y.1.2) h
    have h3 : (t : ℝ) * (1 - t) ≠ 0 := mul_ne_zero (fun h => h0 (Subtype.ext h))
      fun h => h1 (Subtype.ext (sub_eq_zero.1 h).symm)
    rw [Subtype.ext (smul_right_injective _ h3 h2)]
  let v : C(Suspended, K) := hq.lift F hF
  have hv : v.comp suspend = F := hq.lift_comp F hF
  refine ⟨Suspended, inferInstance, ⟨fun y => y.1.1, by
    exact continuous_fst.comp continuous_subtype_val⟩, direction, v, continuousOn_direction,
    fun y => ?_, fun k a hka => ?_⟩
  · conv_lhs => rw [← suspend_direction y]
    exact congrFun (congrArg DFunLike.coe hv) _
  obtain ⟨φ, rfl⟩ := Submodule.Quotient.mk_surjective _ ι
  obtain ⟨z, hz, hz0, hz1⟩ := exists_quaternionCycle
  refine isUnit_of_map_eq_smul v (z := prismOperator suspend 3 z) ?_ ?_ hka
  · have h0 : homotopySlice suspend 0 = ContinuousMap.const _ ⟨(0, 0), by simp⟩ :=
      ContinuousMap.ext fun q => Subtype.ext (Prod.ext rfl
        (show ((0 : ℝ) * (1 - 0)) • (q : ℍ[ℝ]) = 0 by simp))
    have h1 : homotopySlice suspend 1 = ContinuousMap.const _ ⟨(1, 0), by simp⟩ :=
      ContinuousMap.ext fun q => Subtype.ext (Prod.ext rfl
        (show ((1 : ℝ) * (1 - 1)) • (q : ℍ[ℝ]) = 0 by simp))
    have h2 := singularChainBoundary_prismOperator_succ suspend 2 z
    rw [hz, map_zero, sub_zero, h0, h1] at h2
    exact h2.trans ((congrArg₂ (· - ·) (hz0 _ _) (hz0 _ _)).trans (sub_zero _))
  · rw [← prismOperator_comp, hv, ← linearCombination_pathMap hp hΘ rfl hz hz0 hz1,
      prismOperator_singularChainPush]

end Manifold.P1Fibre
