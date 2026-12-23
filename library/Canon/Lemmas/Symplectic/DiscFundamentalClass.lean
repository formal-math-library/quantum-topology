/-
The class of a disc is the image of the fundamental class of the closed unit disc.
-/
import Canon.Lemmas.FurtherNotions.SkeinCountTests.PuncturedPlane
import Canon.Lemmas.FurtherProofs.SkeinCount.DiscBoundary
import Canon.Lemmas.SingularHomology.CycleClass

/-!
# The fundamental classes of the closed unit disc and of the sphere

The second homology of the closed unit disc relative to its boundary circle has exactly one class
whose boundary is the circle, run through once counterclockwise.  It is a generator, and the class
of a disc `u` in a space is its image under `u`.

## Main results

* `JHolomorphic.exists_fundamentalClass`: the fundamental class of the disc and the class of a disc.
* `JHolomorphic.exists_sphereFundamentalClass`: the same for spheres.
-/

noncomputable section

open Set Metric AlgebraicTopology SkeinsOnBranes FurtherNotions.SkeinCountTests

namespace JHolomorphic

/-- The boundary circle of the closed unit disc. -/
abbrev boundaryDisc : Set (closedBall (0 : ℂ) 1) :=
  Subtype.val ⁻¹' sphere 0 1

/-- The boundary map of the disc relative to the circle is bijective. -/
theorem bijective_boundary_closedBall :
    Function.Bijective (relativeHomology.boundary ℤ univ boundaryDisc (subset_univ _) 1).hom := by
  have : ContractibleSpace (closedBall (0 : ℂ) 1) :=
    (convex_closedBall (0 : ℂ) 1).contractibleSpace ⟨0, mem_closedBall_self zero_le_one⟩
  have : ContractibleSpace (univ : Set (closedBall (0 : ℂ) 1)) :=
    (Homeomorph.Set.univ _).contractibleSpace
  have h (n : ℕ) (hn : n ≠ 0) :
      Subsingleton ((singularChainComplexB ℤ (univ : Set (closedBall (0 : ℂ) 1))).homology n) :=
    subsingleton_singularHomology_of_contractibleSpace (R := ℤ) _ hn _
  constructor
  · rw [injective_iff_map_eq_zero]
    intro z hz
    obtain ⟨x, rfl⟩ := (relativeHomology.boundary_eq_zero_iff ℤ _ _ (subset_univ _) 1 z).1 hz
    rw [(h 2 two_ne_zero).elim x 0, map_zero]
  · exact fun y => (relativeHomology.inclusionHomologyMap_eq_zero_iff ℤ _ _ (subset_univ _) 1 y).1
      ((h 1 one_ne_zero).elim _ _)

/-- The circle as the boundary of the disc. -/
def circleHomeomorph : Circle ≃ₜ boundaryDisc where
  toFun z := ⟨⟨z, mem_closedBall_zero_iff.2 (Circle.norm_coe z).le⟩,
    mem_sphere_zero_iff_norm.2 (Circle.norm_coe z)⟩
  invFun w := ⟨w.1.1, w.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

/-- The boundary circle, run through once counterclockwise. -/
def boundaryCircle : (singularChainComplexB ℤ boundaryDisc).homology 1 :=
  cycleClass ℤ (singularChainComplexB ℤ boundaryDisc) 1 (singularChainComplexB.ofSimplex ℤ 1
    ((circleHomeomorph : C(Circle, boundaryDisc)).comp (TopCat.circleLoopSimplex 1)))

/-- The boundary circle turns once. -/
theorem turn_boundaryCircle :
    turn (circleHomeomorph.symm : C(boundaryDisc, Circle)) boundaryCircle = 2 * Real.pi := by
  rw [boundaryCircle, singularChainComplexB.ofSimplex_int]
  refine (turn_cycleClass _ _ ((isCycle_succ_iff ℤ 0 _).2 ?_)).trans ?_
  · refine (d_simplexChain (n := 0) _).trans ?_
    rw [Fin.sum_univ_two, ContinuousMap.comp_assoc, ContinuousMap.comp_assoc,
      TopCat.circleLoopSimplex_comp_stdFace, TopCat.circleLoopSimplex_comp_stdFace]
    simp
  · rw [turnChain_simplexChain]
    exact (TopCat.sweptAngle_circleLoopSimplex 1).trans (by simp)

/-- The first homology of the boundary circle is `ℤ`, by the number of turns. -/
theorem exists_turn_equiv :
    ∃ φ : (singularChainComplexB ℤ boundaryDisc).homology 1 ≃+ ℤ,
      ∀ x, turn (circleHomeomorph.symm : C(boundaryDisc, Circle)) x = 2 * Real.pi * φ x := by
  let C := ModuleCat.of ℤ (ULift.{0} ℤ)
  let down : C ≃ₗ[ℤ] ℤ := ULift.moduleEquiv
  obtain ⟨ψ₁⟩ := nonempty_singularHomology_sphere_linearEquiv C (d := 1) one_ne_zero
  let h : boundaryDisc ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 := circleHomeomorph.symm.trans
    (Complex.orthonormalBasisOneI.repr.toHomeomorph.subtype fun z =>
      (mem_sphere_zero_iff_norm (a := z)).trans (by simp))
  obtain ⟨k, hk⟩ := exists_turn_hom (circleHomeomorph.symm : C(boundaryDisc, Circle))
  have h1 : k boundaryCircle = 1 := by
    have h := (hk boundaryCircle).symm.trans turn_boundaryCircle
    exact_mod_cast mul_left_cancel₀ (by positivity : (2 * Real.pi : ℝ) ≠ 0)
      (h.trans (mul_one _).symm)
  exact ⟨AddEquiv.ofBijective k (bijective_of_apply_eq_one
    (((singularHomologyLinearEquivOfHomotopyEquiv C 1 h.toHomotopyEquiv).trans
      ψ₁).trans down).toAddEquiv k h1), hk⟩

/-- **The class of a disc is the image of the fundamental class.**  The second homology of the
closed unit disc `D` relative to its boundary circle has exactly one class `[D, ∂D]` whose boundary
is the circle, run through once counterclockwise.  This class generates the group, and the class of
a disc `u` with boundary in `L` is `u_*[D, ∂D]`. -/
theorem exists_fundamentalClass :
    ∃ z : relativeHomology ℤ univ boundaryDisc (subset_univ _) 2,
      (Function.Bijective fun k : ℤ => k • z) ∧
      (∀ w, w = z ↔
        (relativeHomology.boundary ℤ univ boundaryDisc (subset_univ _) 1).hom w = boundaryCircle) ∧
      ∀ {M : Type} [TopologicalSpace M] (L : Set M) (u : ℂ → M)
        (hu : ContinuousOn u (closedBall 0 1)) (hL : MapsTo u (sphere 0 1) L), discClass L u =
        (relativeHomology.map ℤ ⟨(closedBall 0 1).domRestrict u, hu.domRestrict⟩
          (subset_univ boundaryDisc) (subset_univ L) (mapsTo_univ _ _) (fun _ hw => hL hw) 2).hom
            z := by
  have hr : ∀ w : ℂ, (max 1 ‖w‖)⁻¹ • w ∈ closedBall (0 : ℂ) 1 := fun w => by
    rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg (by positivity),
      inv_mul_le_one₀ (by positivity)]
    exact le_max_right _ _
  let r : C(ℂ, closedBall (0 : ℂ) 1) := ⟨fun w => ⟨(max 1 ‖w‖)⁻¹ • w, hr w⟩, Continuous.subtype_mk
    (((continuous_const.max continuous_norm).inv₀ fun w => by positivity).smul continuous_id) _⟩
  have hr1 : ∀ w ∈ closedBall (0 : ℂ) 1, (r w : ℂ) = w := fun w hw => by
    show (max 1 ‖w‖)⁻¹ • w = w
    rw [max_eq_left (mem_closedBall_zero_iff.1 hw), inv_one, one_smul]
  have hrL : MapsTo r (sphere 0 1) boundaryDisc := fun w hw => by
    rw [mem_preimage, hr1 w (sphere_subset_closedBall hw)]
    exact hw
  obtain ⟨φ, hφ⟩ := exists_turn_equiv
  have hpi : (2 * Real.pi : ℝ) ≠ 0 := by positivity
  have hz : (relativeHomology.boundary ℤ univ boundaryDisc (subset_univ _) 1).hom
      (discClass boundaryDisc r) = boundaryCircle := by
    have h := (SkeinCount.turn_boundary_discClass r.continuous.continuousOn hrL
      (circleHomeomorph.symm : C(boundaryDisc, Circle)) (n := 1) fun w hw =>
        (hr1 w (sphere_subset_closedBall hw)).trans (zpow_one w).symm)
    rw [Int.cast_one, mul_one, ← turn_boundaryCircle, hφ, hφ] at h
    exact φ.injective (by exact_mod_cast mul_left_cancel₀ hpi h)
  have hφ1 : φ boundaryCircle = 1 := by
    have h := (hφ boundaryCircle).symm.trans turn_boundaryCircle
    exact_mod_cast mul_left_cancel₀ hpi (h.trans (mul_one _).symm)
  refine ⟨discClass boundaryDisc r, ?_, fun w => ?_, fun L u hu hL => ?_⟩
  · refine (Function.Bijective.of_comp_iff' (φ.bijective.comp bijective_boundary_closedBall) _).1 ?_
    convert Function.bijective_id using 1
    funext k
    simp only [Function.comp_apply, map_zsmul, hz, hφ1, smul_eq_mul, mul_one, id]
  · exact bijective_boundary_closedBall.1.eq_iff.symm.trans (by rw [hz])
  · exact (SkeinCount.discClass_congr hu hL fun w hw => congrArg u (hr1 w hw).symm).trans
      (SkeinCount.map_discClass ⟨(closedBall 0 1).domRestrict u, hu.domRestrict⟩
        (fun _ hw => hL hw) r.continuous.continuousOn hrL).symm

/-- **The class of a sphere is the image of the fundamental class.**  The second homology of the
Riemann sphere has a generator `[S²]` which, relative to the complement of the open unit disc, is
the class of the closed unit disc with its complex orientation; the class of a sphere `v` is
`v_*[S²]`. -/
theorem exists_sphereFundamentalClass :
    ∃ z : relativeHomology ℤ (univ : Set (OnePoint ℂ)) ∅ (subset_univ _) 2,
      (Function.Bijective fun k : ℤ => k • z) ∧
      (relativeHomology.map ℤ (ContinuousMap.id _) (subset_univ ∅)
        (subset_univ ((↑) '' ball (0 : ℂ) 1)ᶜ) (mapsTo_univ _ _) (mapsTo_empty _ _) 2).hom z =
          discClass ((↑) '' ball (0 : ℂ) 1)ᶜ ((↑) : ℂ → OnePoint ℂ) ∧
      ∀ {M : Type} [TopologicalSpace M] (v : C(OnePoint ℂ, M)), sphereClass v =
        (relativeHomology.map ℤ v (subset_univ ∅) (subset_univ ∅) (mapsTo_univ _ _)
          (mapsTo_empty _ _) 2).hom z :=
  ⟨sphereClass id, SkeinCount.bijective_zsmul_sphereClass,
    SkeinCount.map_sphereClass_eq_discClass continuous_id
      (fun _ hw ⟨_, hv, h⟩ => (mem_ball_zero_iff.1 (OnePoint.coe_injective h ▸ hv)).not_ge hw)
      fun ⟨v, _, h⟩ => OnePoint.coe_ne_infty v h,
    fun v => (SkeinCount.map_sphereClass v continuous_id).symm⟩

end JHolomorphic
