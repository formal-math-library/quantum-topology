/-
Bounded normal fields of rigid currents that solve the linearised equation.
-/
import Canon.Lemmas.EmbeddedContact.Nearby.GraphSurface
import Canon.Lemmas.SeibergWitten.VortexPosition.CurrentDirection
import Canon.Lemmas.SeibergWitten.VortexPosition.CylinderKernel
import Canon.Lemmas.SeibergWitten.VortexPosition.SurfaceKernel

/-!
# The kernel of the linearised equation of a rigid current

A rigid current consists of a surface and of cylinders over closed orbits. The cylinders do not
move, and the surface moves only with the time. So bounded normal fields that solve the linearised
equation are multiples of the direction of time, up to tangent vectors.

## Main result

* `SeibergWitten.VortexPosition.exists_eq_sub_of_isNormalSolution`
-/

open Complex EmbeddedContact EmbeddedContact.Flat FarFloer.Taubes Filter Function Manifold Metric
open MonopoleFloer Set SeibergWitten.LargeField SeibergWitten.VortexLine
open FurtherProofs.MonopoleKnot (DataPath)
open scoped ContDiff Manifold Matrix Quaternion Topology

noncomputable section

namespace EmbeddedContact.RigidCurrent

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {α α' : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ}
  {J : (x : M) → TangentSpace (𝓡 3) x →L[ℝ] TangentSpace (𝓡 3) x}
  {X : M → ℝ × Space →L[ℝ] ℝ × Space} {ι : Type*} {e : Fin 3 → (x : M) → TangentSpace (𝓡 3) x}
  {d : OrientationData α J} {E : TangentBundle (𝓡 3) M → M} {T : ι → LinearTube e}
  {B : ι → ℝ × ℝ → ℂ →L[ℝ] ℂ} {η : ℝ} {l : List ℝ} {p m : Set M →₀ ℕ}
  (C : RigidCurrent d α' X E T B η l p m)

/-- The surface of a rigid current has multiplicity one. -/
theorem currentWeight_eq_one {x : ℝ × M} (hx : x ∈ C.graphCurve.image) :
    currentWeight C.toCurrent x = 1 := by
  have h1 : cylinderWeight C.rest x = 0 := by
    by_contra h
    obtain ⟨D, hD, hxD⟩ := cylinderWeight_ne_zero_iff.1 h
    exact disjoint_left.1 (C.disjoint D hD) hx ⟨mem_univ _, hxD⟩
  rw [toCurrent, currentWeight_add, currentWeight_cylinderCurrent, h1, add_zero]
  exact currentWeight_single hx

/-- The other points lie on the cylinders. -/
theorem exists_mem_rest {x : ℝ × M} (hx : currentWeight C.toCurrent x ≠ 0)
    (hx' : x ∉ C.graphCurve.image) : ∃ D ∈ C.rest.support, x.2 ∈ D := by
  have h1 : currentWeight (.single C.graphCurve.image 1) x = 0 := by
    by_contra h
    obtain ⟨S, hS, hxS⟩ := currentWeight_ne_zero_iff.1 h
    exact hx' (Finset.mem_singleton.1 (Finsupp.support_single_subset hS) ▸ hxS)
  rw [toCurrent, currentWeight_add, currentWeight_cylinderCurrent, h1, zero_add] at hx
  exact cylinderWeight_ne_zero_iff.1 hx

end EmbeddedContact.RigidCurrent

namespace SeibergWitten.VortexPosition

open VortexSurface (IsFlatPath leftMul tangentVector)

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [CompactSpace Y] [T2Space Y]
  {P : DataPath Y} {o : Manifold.Orientation (𝓡 3) Y}
  {α α' : (y : Y) → TangentSpace (𝓡 3) y [⋀^Fin 1]→L[ℝ] ℝ}
  {J : (x : Y) → TangentSpace (𝓡 3) x →L[ℝ] TangentSpace (𝓡 3) x} {v : Y → Fin 3 → ℝ}
  {Γ : ((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
    (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of Y)} {L L₁ : ℝ} {ι : Type*}
  {T : ι → LinearTube (P.frame 0)} {d : OrientationData α J}
  (hα : Manifold3.IsContactForm o α) (hn : Manifold3.IsNondegenerateReeb α)
  (hP : IsFlatPath P o α α' v L₁ T) (hL : L < L₁) (hJ : IsRegularStructure α J)
  (R : RigidCurrents d Γ L α' (leftMul (P.isLocalFrameOn 0) v) T) (k : Fin R.card)

include hα hn hP hL hJ

/-- **The kernel of the linearised equation** of a rigid current: bounded solutions are multiples of
the translation, up to tangent vectors. -/
theorem exists_eq_sub_of_isNormalSolution {V : ℝ × Y → ℍ[ℝ]}
    (hV : IsNormalSolution (P.isLocalFrameOn 0) v (simplePart (R.current k).toCurrent) V)
    (hb : ∃ M, ∀ p, ‖V p‖ ≤ M) : ∃ c : ℝ, ∀ K Ψ J,
      IsAxisChart (P.isLocalFrameOn 0) v K (simplePart (R.current k).toCurrent) Ψ J →
        ∃ a, boxQuaternion (P.isLocalFrameOn 0) Ψ 0 (a, 0) = V (Ψ 0) - c := by
  have hR := hP.isReebFrame
  have hX := isTamedStructure_leftMul hR
  set C := R.current k
  obtain ⟨n, x₀, κ, Ω, hbox, hcover⟩ := C.exists_isNormalBox
  have hs := C.isFramedCurve.isCurve.2.2.2.2.1
  have hf := C.isRigidGraph.contMDiffOn
  set W := (C.graph R.addition C.function).map with hW
  have hWZ (z : C.curve.Domain) (hz : z ∈ C.curve.interior) : W z ∈ simplePart C.toCurrent :=
    C.currentWeight_eq_one (C.image_graph ▸ mem_image_of_mem _ hz)
  obtain ⟨r', hr', hfr'⟩ := C.isRigidGraph.exists_lt
  have hfr (z : C.curve.Domain) (hz : z ∈ C.curve.interior) : ‖C.function z‖ < C.radius :=
    ((norm_fst_le (fieldJet C.field C.function z)).trans (hfr' z hz)).trans_lt hr'
  have h1 : ∃ z ∈ C.curve.interior, ∀ c, normalDeriv α J R.addition C.curve C.frame C.field z
      (C.function z) (c, (show ℂ →L[ℝ] ℂ from mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) C.function z)
        (C.field z * c)) ≠ tangentVector (P.frame 0) (W z) 1 := by
    obtain ⟨z', hz', h1⟩ := exists_forall_curveDeriv_ne hα hn hP hL hJ R k
    obtain ⟨z, hz, rfl⟩ := C.bijOn.surjOn hz'
    obtain ⟨j, ζ, hζ, hζz⟩ := mem_iUnion.1 (hcover hz)
    have h2 (c : ℂ) := curveDeriv_moved (Y := C.field) (((hbox j).contMDiffAt_constantMove hs hζ
      (hfr _ (hζz ▸ hz))).mdifferentiableAt (by simp)) ((hf.contMDiffAt (isOpen_punctured.mem_nhds
        (hζz ▸ hz))).mdifferentiableAt (by simp)) c
    have h3 := (hbox j).isInvertible_normalDeriv hζ (hfr _ (hζz ▸ hz))
    rw [hζz] at h2 h3
    have h4 : z ∈ immersedPart (C.graph R.addition C.function) := by
      refine ⟨hz, (injective_iff_map_eq_zero _).2 fun w hw => ?_⟩
      have h5 := C.isFramedCurve.isSurfaceField.ne_zero _ hz
      have h6 := h2 (w / C.field z)
      rw [mul_div_cancel₀ _ h5] at h6
      have h7 := congrArg Prod.fst (h3.injective ((h6.symm.trans hw).trans (map_zero _).symm))
      exact (div_eq_zero_iff.1 h7).resolve_right h5
    have : T2Space (C.graph R.addition C.function).Domain := C.t2Space
    have : T2Space C.graphCurve.Domain := C.isTamedCurve.2.1
    refine ⟨z, hz, fun c hc => ?_⟩
    have h5 := (C.isCarried.curveDeriv_eq C.isTamedCurve.2.2.2.2.1 h4 (C.field z * c)).symm.trans
      ((h2 c).trans hc)
    exact h1 _ (h5.trans (by simp [tangentVector]; rfl))
  obtain ⟨c, hc⟩ := hV.exists_eq_sub hs hR.contMDiff hR.dotProduct_self hbox hcover hf
    C.isFramedCurve.isSurfaceField C.isRigidGraph.exists_lt hW hWZ C.continuous_weight
    C.tsupport_subset C.isRigidGraph.isRegularTerm h1 hb
  refine ⟨c, fun K Ψ J' h => ?_⟩
  have h0 : currentWeight C.toCurrent (Ψ 0) = 1 := (h.mem_iff 0 (mem_ball_self two_pos)).2 rfl
  by_cases hg : Ψ 0 ∈ C.graphCurve.image
  · rw [← C.image_graph] at hg
    obtain ⟨z, hz, hzΨ⟩ := hg
    obtain ⟨a, ha⟩ := hc z hz
    rw [← hzΨ]
    exact h.exists_eq_of_surface hs hR.contMDiff hR.dotProduct_self hbox hcover hf hfr hW hWZ hz
      hzΨ.symm ha
  · obtain ⟨D, hD, hxD⟩ := C.exists_mem_rest (h0.trans_ne one_ne_zero) hg
    obtain ⟨i, rfl⟩ : ∃ i, (T i).orbit = D := by
      have h2 : D ∈ (R.upper k).1.1.support := Finsupp.mem_support_iff.2 ((Nat.pos_of_ne_zero
        (Finsupp.mem_support_iff.1 hD)).trans_le (C.rest_le hR.isContactForm hX D).1).ne'
      obtain ⟨γ, τ, hγ, hτ, rfl⟩ := exists_isReebOrbit_lt hα (R.upper k).1.2.1.1 (R.upper k).2 h2
      exact hP.exists_orbit_eq γ τ hγ (hτ.trans hL)
    have h2 : univ ×ˢ (T i).orbit ⊆ simplePart C.toCurrent := fun x hx =>
      (C.currentWeight_eq_rest hR.isContactForm hD hx.2).trans
        ((C.currentWeight_eq_rest hR.isContactForm hD hxD).symm.trans h0)
    have h3 : (T i).IsNondegenerate := fun w hw hp =>
      hP.isFlatBelow.isNondegenerate i 1 one_pos w hw (by simpa using hp)
    obtain ⟨a, ha⟩ := exists_eq_of_isNormalSolution_cylinder hR.dotProduct_self (hP.isAdapted i) h3
      h2 hV hb h hxD
    obtain ⟨a', ha'⟩ := exists_eq_of_isNormalSolution_cylinder hR.dotProduct_self (hP.isAdapted i)
      h3 h2 (hV.one hR.contMDiff hR.dotProduct_self) ⟨1, fun p => norm_one.le⟩ h hxD
    refine ⟨a - c • a', ?_⟩
    have h4 : ((a - c • a', 0) : ℂ × ℂ) = (a, 0) - c • (a', 0) := by simp
    rw [h4, map_sub, map_smul, ha, ha']
    congr 1
    ext <;> simp

end SeibergWitten.VortexPosition
