/-
Equations that orient the solutions along a trajectory.
-/
import Canon.Lemmas.FurtherTheory.MonopoleFloer.OrientedSolutions
import Canon.Lemmas.MonopoleFloer.SectionDeriv
import Canon.Lemmas.MonopoleFloer.Signs.KernelBasis
import Canon.Lemmas.MonopoleFloer.Signs.RadialPart
import Canon.Lemmas.MonopoleFloer.Signs.Velocity
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Signs.SwitchFamily
import Canon.MonopoleFloer.Orientation.NormalBorder

/-!
# Equations that orient the solutions along a trajectory

The further equations of a border orient the solutions of the linearised flow equation along a
trajectory.  The rigid ones are oriented by the velocity, which spans the solutions.  From an
unstable to a stable class there is one more solution, which points out of the boundary.  Where the
solutions form a plane, at a zero of a section, they are oriented by the derivative of the section.

## Main definition

* `MonopoleFloer.HasEquations`: the equations of a kind are those with one orientation.

## Main results

* `MonopoleFloer.hasEquations_velocity`, `MonopoleFloer.hasEquations_sectionDeriv`: rigid
  trajectories and those at zeros of a section.
* `MonopoleFloer.hasEquations_normal`, `MonopoleFloer.hasEquations_normalPlane`: those inside the
  boundary from unstable to stable classes.
-/

open scoped Manifold ContDiff Quaternion RealInnerProductSpace Topology
open Set Manifold MeasureTheory Filter
open FurtherProofs.MonopoleKnot
open SeibergWitten (direction)
open SingularInstanton (Border)

noncomputable section

namespace MonopoleFloer

/-- The velocity of a translate. -/
theorem velocity_translate {Y : Type*} (γ : ℝ → BlownUp Y) (τ : ℝ) :
    velocity (fun t => γ (t + τ)) = shift (-τ) (velocity γ) := by
  funext t
  have h : tangentTimeDeriv (coordinates fun t => γ (t + τ)) t =
      tangentTimeDeriv (coordinates γ) (t + τ) := by
    refine Prod.ext (funext fun y => funext fun k => ?_) (Prod.ext ?_ (funext fun y => ?_))
    · exact deriv_comp_add_const (fun r => (γ r).form y k) τ t
    · exact deriv_comp_add_const (fun r => (γ r).radius) τ t
    · exact deriv_comp_add_const (fun r => (γ r).spinor y) τ t
  simp only [velocity, shift, h, sub_neg_eq_add]

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [MeasurableSpace Y] [BorelSpace Y]
  {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}
  (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)
  (u : (x : Y) → TangentSpace (𝓡 3) x) (q : Field Y → Field Y)

/-- The condition `E` on borders is met along `γ` by those that are positive on a basis of the
kernel of the operator, and only by such ones for the translates of `γ` by times in `S`. -/
def HasEquations (E : (ℝ → BlownUp Y) → Border (ExtendedPath Y) (ExtendedPath Y) → Prop) (S : Set ℝ)
    (γ : ℝ → BlownUp Y) : Prop :=
  ∃ (n : ℕ) (w : Fin n → ExtendedPath Y),
    (∀ j, w j ∈ weightedPaths Y ∧ pathOperator he u q γ (fun _ => 0) (w j) = 0) ∧
    LinearIndependent ℝ w ∧
    (∀ v ∈ weightedPaths Y, pathOperator he u q γ (fun _ => 0) v = 0 →
      v ∈ Submodule.span ℝ (range w)) ∧
    (∀ β, IsPositiveOn β w → E γ β) ∧ ∀ τ ∈ S, ∀ β : Border (ExtendedPath Y) (ExtendedPath Y),
      β.IsFraming (pathOperator he u q (fun t => γ (t + τ)) fun _ => 0) (weightedPaths Y)
        (weightedPaths Y) (evalForms Y) → E (fun t => γ (t + τ)) β →
          IsPositiveOn β fun j => shift (-τ) (w j)

variable {he u q}

/-- The derivative of a section along the variations that slow paths hold. -/
theorem IsBasepointSection.isLinearMap_sectionDeriv [CompactSpace Y] {p : Y} {σ : BlownUp Y → ℂ}
    (hσ : IsBasepointSection e (direction he u) p σ) {γ : ℝ → BlownUp Y}
    (hγ : ∀ t, IsConfiguration e (γ t)) : IsLinearMap ℝ fun w : slowPaths Y 0 =>
      sectionDeriv σ γ fun t => toTangent e (γ t) (w.1 t).2 := by
  have h := isLinearMap_toTangent (δ := 0) he (hγ 0).1.2.continuous 0
  have hs (w : slowPaths Y 0) := (isTangent_toTangent he (hγ 0) (isSmoothField_slice w.2.2.1 0)).1
  have key (a b : ℝ) (v w : slowPaths Y 0) :
      sectionDeriv σ γ (fun t => toTangent e (γ t) ((a • v + b • w).1 t).2) =
        a • sectionDeriv σ γ (fun t => toTangent e (γ t) (v.1 t).2) +
          b • sectionDeriv σ γ fun t => toTangent e (γ t) (w.1 t).2 := by
    have h1 := hσ.deriv_move_add_smul he u (hγ 0).1 (hs v) (hs w) a b
    rw [sectionDeriv, show toTangent e (γ 0) ((a • v + b • w).1 0).2 = _ from
      (h.map_add _ _).trans (congrArg₂ (· + ·) (h.map_smul a v) (h.map_smul b w)), h1]
    rfl
  exact ⟨fun v w => by simpa using key 1 1 v w, fun a v => by simpa using key a 0 v 0⟩

/-- The orientation of the complex numbers. -/
private theorem det_pos_of_im_pos {x y : ℂ} (h : 0 < (starRingEnd ℂ x * y).im) {a b c d : ℝ}
    (h1 : 1 = a • x + b • y) (h2 : Complex.I = c • x + d • y) : 0 < a * d - c * b := by
  have h3 : (starRingEnd ℂ (a • x + b • y) * (c • x + d • y)).im =
      (a * d - c * b) * (starRingEnd ℂ x * y).im := by
    simp
    ring
  rw [← h1, ← h2] at h3
  exact pos_of_mul_pos_left (h3 ▸ by simp) h.le

variable [CompactSpace Y] [T2Space Y] [ConnectedSpace Y]
  (hu : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
    (fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) Y))) (hu0 : ∀ x, u x ≠ 0) (hq : IsTame he u q)
  (hN : ∀ c, IsCriticalPoint he u q c → IsNondegenerate he u q c)
  {a b : CriticalClass he u q} {γ : ℝ → BlownUp Y} (hγ : IsTrajectory he u q a b γ) {S : Set ℝ}

include hu hu0 hq hN hγ

/-- **Rigid trajectories** are oriented by their velocity. -/
theorem hasEquations_velocity {T : Set (ℝ → Tangent Y)} (hT0 : 0 ∈ T)
    (hT : ∀ v ∈ weightedPaths Y, pathOperator he u q γ (fun _ => 0) v = 0 → ∀ F : ℝ → Y → ℝ,
      (fun t => toTangent e (γ t) (v t).2 + gaugeDirection (e := e) he u (γ t) (F t)) ∈ T)
    (hd : HasDimensionWithin he u q T γ 1) (hv : velocity γ ≠ 0) :
    HasEquations he u q (fun γ β => β.n = 1 ∧ ∀ i, 0 < β.Q (velocity γ) i) S γ := by
  obtain ⟨c, hc, h₀⟩ := hγ.2.2.2.1
  obtain ⟨c', hc', h₁⟩ := hγ.2.2.2.2
  have h1 := velocity_mem_weightedPaths hu hu0 hq hγ (hN _ hc.1) (hN _ hc'.1) h₀ h₁
  have h2 := pathOperator_velocity hu hu0 hq hγ.1 hγ.2.1 hγ.2.2.1
  have hi : LinearIndependent ℝ ![velocity γ] := linearIndependent_unique_iff.2 hv
  refine ⟨1, ![velocity γ], by simp [h1, h2], hi, fun v hv hv0 => ?_,
    fun β ⟨hn, h⟩ => ⟨hn, fun i => ?_⟩, fun τ _ β _ ⟨hn, h⟩ => ⟨hn, ?_⟩⟩
  · exact hd.mem_span hu hu0 hq hγ (hN _ hc.1) (hN _ hc'.1) h₀ h₁ hT0 hi
      (Fin.forall_fin_one.2 ⟨h1, h2, hT _ h1 h2⟩) hv hv0 (hT _ hv hv0)
  · rw [Matrix.det_unique] at h
    rwa [show i = Fin.cast hn.symm 0 from Fin.ext (Nat.lt_one_iff.1 (i.2.trans_eq hn))]
  · rw [Matrix.det_unique]
    have h3 := h (Fin.cast hn.symm 0)
    rw [velocity_translate] at h3
    exact h3

/-- A section transverse to zero has a derivative onto the complex numbers on the solutions. -/
private theorem exists_solution_sectionDeriv_eq {p : Y} {σ : BlownUp Y → ℂ}
    (hσ : IsBasepointSection e (direction he u) p σ) (h0 : σ (γ 0) = 0) {T : Set (ℝ → Tangent Y)}
    (ht : IsTransverseAt he u q σ T γ) (z : ℂ) :
    ∃ w ∈ weightedPaths Y, pathOperator he u q γ (fun _ => 0) w = 0 ∧
      sectionDeriv σ γ (fun t => toTangent e (γ t) (w t).2) = z ∧ ∃ F : ℝ → Y → ℝ,
        (fun t => toTangent e (γ t) (w t).2 + gaugeDirection (e := e) he u (γ t) (F t)) ∈ T := by
  obtain ⟨c, hc, h₀⟩ := hγ.2.2.2.1
  obtain ⟨c', hc', h₁⟩ := hγ.2.2.2.2
  obtain ⟨v, hvT, hv, hv0, rfl⟩ := ht z
  obtain ⟨w, hw, F, hF, -, hvw, hw0⟩ := exists_pathOperator_eq_of_isDecaying hu hu0 hq hγ
    (hN _ hc.1) (hN _ hc'.1) h₀ h₁ hv (R := 0) (fun t _ => congrFun hv0 t) (g := fun _ _ => 0)
      contMDiff_const fun _ _ => rfl
  refine ⟨w, hw, hw0.trans (funext fun t => ?_), ?_, F, funext hvw ▸ hvT⟩
  · simp only [hv0, Pi.zero_apply]
    refine Prod.ext rfl (Prod.ext rfl (funext fun y => ?_))
    simp
  · have hF0 := FarTopology.InstantonClosed.contMDiff_slice hF 0
    have hg := isSmoothField_gaugeDirection he (SeibergWitten.contMDiff_direction he u hu hu0)
      (hγ.2.1 0).1 hF0
    have h1 := hσ.deriv_move_add_smul he u (hγ.2.1 0).1
      (isTangent_toTangent he (hγ.2.1 0) (isSmoothField_slice hw.2.1 0)).1 hg 1 1
    rw [hσ.deriv_move_gaugeDirection he u (hγ.2.1 0).1 hF0 hg h0, smul_zero, add_zero, one_smul,
      one_smul, one_smul, ← hvw] at h1
    exact h1.symm

/-- **Trajectories at zeros of a section** in a plane are oriented by the section. -/
theorem hasEquations_sectionDeriv {p : Y} {σ : BlownUp Y → ℂ}
    (hσ : IsBasepointSection e (direction he u) p σ) (h0 : σ (γ 0) = 0) {T T' : Set (ℝ → Tangent Y)}
    (ht : IsTransverseAt he u q σ T' γ) (hT0 : 0 ∈ T)
    (hT : ∀ v ∈ weightedPaths Y, pathOperator he u q γ (fun _ => 0) v = 0 → ∀ F : ℝ → Y → ℝ,
      (fun t => toTangent e (γ t) (v t).2 + gaugeDirection (e := e) he u (γ t) (F t)) ∈ T)
    (hd : HasDimensionWithin he u q T γ 2) :
    HasEquations he u q (fun γ β => ∃ (h : β.n = 2) (w : Fin 2 → ExtendedPath Y),
      (∀ j, w j ∈ weightedPaths Y ∧ pathOperator he u q γ (fun _ => 0) (w j) = 0) ∧
        0 < (Matrix.of fun i j : Fin 2 => β.Q (w j) (Fin.cast h.symm i)).det ∧
        0 < (starRingEnd ℂ (sectionDeriv σ γ fun t => toTangent e (γ t) (w 0 t).2) *
          sectionDeriv σ γ fun t => toTangent e (γ t) (w 1 t).2).im) {0} γ := by
  obtain ⟨c, hc, h₀⟩ := hγ.2.2.2.1
  obtain ⟨c', hc', h₁⟩ := hγ.2.2.2.2
  have hD := isLinearMap_pathOperator_trajectory hu hu0 hq hγ (hN _ hc.1) (hN _ hc'.1) h₀ h₁
  have hL := hσ.isLinearMap_sectionDeriv hγ.2.1
  have hex := exists_solution_sectionDeriv_eq hu hu0 hq hN hγ hσ h0 ht
  obtain ⟨w₀, hw₀, hD₀, hL₀, -⟩ := hex 1
  obtain ⟨w₁, hw₁, hD₁, hL₁, -⟩ := hex Complex.I
  let W : Fin 2 → slowPaths Y 0 := ![⟨w₀, hw₀⟩, ⟨w₁, hw₁⟩]
  have hw : ∀ j, ![w₀, w₁] j ∈ weightedPaths Y ∧
      pathOperator he u q γ (fun _ => 0) (![w₀, w₁] j) = 0 := by simp [hw₀, hw₁, hD₀, hD₁]
  have hcomb (x y : ℝ) (v v' : slowPaths Y 0) :
      sectionDeriv σ γ (fun t => toTangent e (γ t) ((x • v + y • v').1 t).2) =
        x • sectionDeriv σ γ (fun t => toTangent e (γ t) (v.1 t).2) +
          y • sectionDeriv σ γ fun t => toTangent e (γ t) (v'.1 t).2 :=
    (hL.map_add _ _).trans (congrArg₂ (· + ·) (hL.map_smul x v) (hL.map_smul y v'))
  have hi : LinearIndependent ℝ ![w₀, w₁] := by
    refine LinearIndependent.pair_iff.2 fun x y hxy => ?_
    have h1 := hcomb x y ⟨w₀, hw₀⟩ ⟨w₁, hw₁⟩
    rw [hL₀, hL₁, show x • (⟨w₀, hw₀⟩ : slowPaths Y 0) + y • ⟨w₁, hw₁⟩ = 0 from Subtype.ext hxy,
      hL.map_zero] at h1
    simpa [Complex.ext_iff, eq_comm] using h1
  refine ⟨2, ![w₀, w₁], hw, hi, fun v hv hv0 => ?_, fun β ⟨h, hp⟩ => ⟨h, ![w₀, w₁], hw, hp, ?_⟩,
    fun τ hτ β hβ ⟨h, w, hw', hp, ho⟩ => ?_⟩
  · exact hd.mem_span hu hu0 hq hγ (hN _ hc.1) (hN _ hc'.1) h₀ h₁ hT0 hi
      (fun j => ⟨(hw j).1, (hw j).2, hT _ (hw j).1 (hw j).2⟩) hv hv0 (hT _ hv hv0)
  · simp [hL₀, hL₁]
  · obtain rfl : τ = 0 := hτ
    simp only [add_zero] at hβ hw' ho
    simp only [neg_zero, isTimeShift_shift.zero]
    choose A hA using fun j => FurtherTheory.exists_eq_sum_of_det_pos (U0 := slowPaths Y 0)
      (T0 := slowPaths Y 0) hβ hD hw' ⟨h, hp⟩ (hw j).1 (hw j).2
    refine FurtherTheory.det_pos_of_eq_sum (U0 := slowPaths Y 0) (T0 := slowPaths Y 0) hβ
      (fun j => (hw' j).1) ⟨h, hp⟩ (A := Matrix.of fun i j => A j i) ?_ hA
    have h1 (j : Fin 2) := hcomb (A j 0) (A j 1) ⟨w 0, (hw' 0).1⟩ ⟨w 1, (hw' 1).1⟩
    have h2 (j : Fin 2) : (A j 0 • (⟨w 0, (hw' 0).1⟩ : slowPaths Y 0) +
        A j 1 • ⟨w 1, (hw' 1).1⟩).1 = ![w₀, w₁] j :=
      (Fin.sum_univ_two fun i => A j i • w i).symm.trans (hA j).symm
    simp only [h2] at h1
    have h3 := hL₀.symm.trans (h1 0)
    have h4 := hL₁.symm.trans (h1 1)
    rw [Matrix.det_fin_two]
    exact det_pos_of_im_pos ho h3 h4

/-- **From an unstable to a stable class** reducible trajectories are oriented by their velocity and
the outward normal. -/
theorem hasEquations_normal (hr : ∀ t, (γ t).radius = 0) (ha : a ∈ unstableClasses he u q)
    (hb : b ∈ stableClasses he u q) (hd : HasReducibleDimension he u q γ 1)
    (hv : velocity γ ≠ 0) : HasEquations he u q (fun γ β => ∃ w ∈ weightedPaths Y,
      pathOperator he u q γ (fun _ => 0) w = 0 ∧ PointsOutward e γ w ∧
        IsPositiveOn β ![velocity γ, w]) S γ := by
  obtain ⟨c, hc, h₀⟩ := hγ.2.2.2.1
  obtain ⟨c', hc', h₁⟩ := hγ.2.2.2.2
  obtain ⟨w₀, hw₀, hD₀, hneg, hw₀'⟩ := exists_normal_solution hu hu0 hq hγ hr ha hb
  have h1 := velocity_mem_weightedPaths hu hu0 hq hγ (hN _ hc.1) (hN _ hc'.1) h₀ h₁
  have h2 := pathOperator_velocity hu hu0 hq hγ.1 hγ.2.1 hγ.2.2.1
  have hD := isLinearMap_pathOperator_trajectory hu hu0 hq hγ (hN _ hc.1) (hN _ hc'.1) h₀ h₁
  have hφ (t : ℝ) := (hγ.2.1 t).1.2.continuous
  -- the radial parts
  let ρ (t : ℝ) : slowPaths Y 0 →ₗ[ℝ] ℝ := LinearMap.fst ℝ ℝ _ ∘ₗ LinearMap.snd ℝ _ _ ∘ₗ
    (isLinearMap_toTangent (δ := 0) he (hφ t) t).mk'
  have hρ (t : ℝ) : ρ t ⟨velocity γ, h1⟩ = 0 := by
    have h3 := toTangent_of_isTangent he (hγ.2.1 t) (isTangent_tangentTimeDeriv he hγ.1 hγ.2.1 t)
    have h4 : ρ t ⟨velocity γ, h1⟩ = (tangentTimeDeriv (coordinates γ) t).2.1 :=
      congrArg (fun v => v.2.1) h3
    rw [h4]
    simp [tangentTimeDeriv, coordinates, hr]
  -- the other solutions
  have key (v : slowPaths Y 0) (hv0 : pathOperator he u q γ (fun _ => 0) v = 0) :
      ∃ x y : ℝ, (∀ t, ρ t v = y * ρ t ⟨w₀, hw₀⟩) ∧ v = x • ⟨velocity γ, h1⟩ + y • ⟨w₀, hw₀⟩ := by
    obtain ⟨y, hy⟩ := hw₀' v v.2 hv0
    set z := v - y • (⟨w₀, hw₀⟩ : slowPaths Y 0) with hz
    have h3 : pathOperator he u q γ (fun _ => 0) z = 0 := by
      have h3 := hD.map_add z (y • ⟨w₀, hw₀⟩)
      rw [hz, sub_add_cancel, hv0, hD.map_smul, hD₀, smul_zero, add_zero] at h3
      exact h3.symm
    have h4 (t : ℝ) : ρ t z = 0 := by
      rw [map_sub, map_smul, sub_eq_zero]
      exact hy t
    have h5 := HasDimensionWithin.mem_span hu hu0 hq hγ (hN _ hc.1) (hN _ hc'.1) h₀ h₁
      (T := boundaryVariations) (fun _ => rfl) hd (w := ![velocity γ])
        (linearIndependent_unique_iff.2 hv) (Fin.forall_fin_one.2 ⟨h1, h2, fun F t =>
          (add_zero _).trans (hρ t)⟩) z.2 h3 fun F t => (add_zero _).trans (h4 t)
    rw [Matrix.range_cons, Matrix.range_empty, union_empty, Submodule.mem_span_singleton] at h5
    obtain ⟨x, hx⟩ := h5
    exact ⟨x, y, hy, by
      rw [← sub_eq_iff_eq_add]
      exact Subtype.ext hx.symm⟩
  have hi : LinearIndependent ℝ ![velocity γ, w₀] := by
    refine LinearIndependent.pair_iff.2 fun x y hxy => ?_
    have h3 : ρ 0 (x • ⟨velocity γ, h1⟩ + y • ⟨w₀, hw₀⟩) = 0 :=
      (congrArg (ρ 0) (Subtype.ext hxy)).trans (map_zero _)
    rw [map_add, map_smul, map_smul, hρ, smul_zero, zero_add, smul_eq_zero] at h3
    obtain rfl := h3.resolve_right (hneg 0).ne
    rw [zero_smul, add_zero] at hxy
    exact ⟨(smul_eq_zero.1 hxy).resolve_right hv, rfl⟩
  refine ⟨2, ![velocity γ, w₀], by simp [h1, h2, hw₀, hD₀], hi, fun v hv hv0 => ?_,
    fun β h => ⟨w₀, hw₀, hD₀, hneg 0, h⟩, fun τ _ β hβ ⟨w', hw', hD', hout, hp⟩ => ?_⟩
  · obtain ⟨x, y, -, h3⟩ := key ⟨v, hv⟩ hv0
    rw [show v = x • velocity γ + y • w₀ from congrArg Subtype.val h3]
    exact add_mem (Submodule.smul_mem _ _ (Submodule.subset_span ⟨0, rfl⟩))
      (Submodule.smul_mem _ _ (Submodule.subset_span ⟨1, rfl⟩))
  · obtain ⟨w'', hw'', -⟩ := (arePaths_slowSections (he := he) (δ := 0)).exists_move τ ⟨w', hw'⟩
    have h3 : pathOperator he u q γ (fun _ => 0) w'' = 0 := by
      rw [hw'', pathOperator_shift, hD']
      rfl
    obtain ⟨x, y, h4, h5⟩ := key w'' h3
    have h6 : ρ τ w'' < 0 := by
      have h6 : ρ τ w'' = (toTangent e (γ τ) (shift τ w' τ).2).2.1 := by rw [← hw'']; rfl
      rw [h6, shift, sub_self]
      simpa only [PointsOutward, zero_add] using hout
    have hy : 0 < y := pos_of_mul_neg_left (h4 τ ▸ h6) (hneg τ).le
    obtain ⟨v, hv, -⟩ := (arePaths_slowSections (he := he) (δ := 0)).exists_move (-τ)
      ⟨velocity γ, h1⟩
    have h7 : w' = x • shift (-τ) (velocity γ) + y • shift (-τ) w₀ := by
      have h7 := congrArg (fun v : slowPaths Y 0 => shift (-τ) v.1) h5
      rw [hw'', isTimeShift_shift.add, neg_add_cancel, isTimeShift_shift.zero] at h7
      exact h7
    rw [velocity_translate] at hp
    refine FurtherTheory.det_pos_of_eq_sum (U0 := slowPaths Y 0) (T0 := slowPaths Y 0) hβ
      (Fin.forall_fin_two.2 ⟨hv ▸ v.2, hw'⟩) hp (A := !![1, -(y⁻¹ * x); 0, y⁻¹])
        (by simpa [Matrix.det_fin_two] using hy) (Fin.forall_fin_two.2 ⟨?_, ?_⟩)
    · simp [Fin.sum_univ_two]
    · simp only [Fin.sum_univ_two, h7]
      simp [smul_smul, hy.ne']

/-- **From an unstable to a stable class** reducible trajectories at zeros of a section, in a plane,
are oriented by the section and the outward normal. -/
theorem hasEquations_normalPlane {p : Y} {σ : BlownUp Y → ℂ}
    (hσ : IsBasepointSection e (direction he u) p σ) (h0 : σ (γ 0) = 0)
    (ht : IsTransverseAt he u q σ boundaryVariations γ) (hr : ∀ t, (γ t).radius = 0)
    (ha : a ∈ unstableClasses he u q) (hb : b ∈ stableClasses he u q)
    (hd : HasReducibleDimension he u q γ 2) :
    HasEquations he u q (fun γ β => ∃ w : Fin 3 → ExtendedPath Y,
      (∀ j, w j ∈ weightedPaths Y ∧ pathOperator he u q γ (fun _ => 0) (w j) = 0) ∧
      (∀ j ≠ 2, (toTangent e (γ 0) (w j 0).2).2.1 = 0) ∧ PointsOutward e γ (w 2) ∧
      0 < (starRingEnd ℂ (sectionDeriv σ γ fun t => toTangent e (γ t) (w 0 t).2) *
        sectionDeriv σ γ fun t => toTangent e (γ t) (w 1 t).2).im ∧
      IsPositiveOn β w) {0} γ := by
  obtain ⟨c, hc, h₀⟩ := hγ.2.2.2.1
  obtain ⟨c', hc', h₁⟩ := hγ.2.2.2.2
  have hD := isLinearMap_pathOperator_trajectory hu hu0 hq hγ (hN _ hc.1) (hN _ hc'.1) h₀ h₁
  have hL := hσ.isLinearMap_sectionDeriv hγ.2.1
  have hex := exists_solution_sectionDeriv_eq hu hu0 hq hN hγ hσ h0 ht
  obtain ⟨w₀, hw₀, hD₀, hL₀, F₀, hF₀⟩ := hex 1
  obtain ⟨w₁, hw₁, hD₁, hL₁, F₁, hF₁⟩ := hex Complex.I
  obtain ⟨w₂, hw₂, hD₂, hneg, hw₂'⟩ := exists_normal_solution hu hu0 hq hγ hr ha hb
  -- the radial parts
  let ρ (t : ℝ) : slowPaths Y 0 →ₗ[ℝ] ℝ := LinearMap.fst ℝ ℝ _ ∘ₗ LinearMap.snd ℝ _ _ ∘ₗ
    (isLinearMap_toTangent (δ := 0) he (hγ.2.1 t).1.2.continuous t).mk'
  have hρ₀ (t : ℝ) : ρ t ⟨w₀, hw₀⟩ = 0 := (add_zero _).symm.trans (hF₀ t)
  have hρ₁ (t : ℝ) : ρ t ⟨w₁, hw₁⟩ = 0 := (add_zero _).symm.trans (hF₁ t)
  let L : slowPaths Y 0 →ₗ[ℝ] ℂ := hL.mk'
  have hL₀' : L ⟨w₀, hw₀⟩ = 1 := hL₀
  have hL₁' : L ⟨w₁, hw₁⟩ = Complex.I := hL₁
  have hw : ∀ j, ![w₀, w₁, w₂] j ∈ weightedPaths Y ∧
      pathOperator he u q γ (fun _ => 0) (![w₀, w₁, w₂] j) = 0 := by
    simp [Fin.forall_fin_succ, hw₀, hw₁, hw₂, hD₀, hD₁, hD₂]
  have hi : LinearIndependent ℝ ![w₀, w₁, w₂] := by
    refine Fintype.linearIndependent_iff.2 fun x hx => ?_
    have h1 : x 0 • (⟨w₀, hw₀⟩ : slowPaths Y 0) + x 1 • ⟨w₁, hw₁⟩ + x 2 • ⟨w₂, hw₂⟩ = 0 :=
      Subtype.ext ((Fin.sum_univ_three fun i => x i • ![w₀, w₁, w₂] i).symm.trans hx)
    have h2 : x 2 = 0 := by
      have h2 := congrArg (ρ 0) h1
      simp only [map_add, map_smul, hρ₀, hρ₁, smul_zero, add_zero, zero_add, map_zero,
        smul_eq_zero] at h2
      exact h2.resolve_right (hneg 0).ne
    have h3 := congrArg L h1
    simp only [map_add, map_smul, hL₀', hL₁', h2, zero_smul, add_zero, map_zero,
      Complex.ext_iff] at h3
    simpa [Fin.forall_fin_succ, h2] using h3
  have hr2 : ![w₀, w₁] = ![w₀, w₁, w₂] ∘ Fin.castSucc :=
    funext (Fin.forall_fin_two.2 ⟨rfl, rfl⟩)
  refine ⟨3, ![w₀, w₁, w₂], hw, hi, fun v hv hv0 => ?_, fun β hp => ⟨![w₀, w₁, w₂], hw,
    ?_, hneg 0, by simp [hL₀, hL₁], hp⟩, fun τ hτ β hβ ⟨w, hw', hr', hout, ho, hp⟩ => ?_⟩
  · obtain ⟨y, hy⟩ := hw₂' v hv hv0
    set z := (⟨v, hv⟩ : slowPaths Y 0) - y • (⟨w₂, hw₂⟩ : slowPaths Y 0) with hz
    have h3 : pathOperator he u q γ (fun _ => 0) z = 0 := by
      have h3 := hD.map_add z (y • ⟨w₂, hw₂⟩)
      rw [hz, sub_add_cancel, hv0, hD.map_smul, hD₂, smul_zero, add_zero] at h3
      exact h3.symm
    have h4 (t : ℝ) : ρ t z = 0 := by
      rw [map_sub, map_smul, sub_eq_zero]
      exact hy t
    have h5 := HasDimensionWithin.mem_span hu hu0 hq hγ (hN _ hc.1) (hN _ hc'.1) h₀ h₁
      (T := boundaryVariations) (fun _ => rfl) hd (w := ![w₀, w₁])
        (hr2 ▸ hi.comp _ (Fin.castSucc_injective 2)) (Fin.forall_fin_two.2 ⟨⟨hw₀, hD₀, fun F t =>
          (add_zero _).trans (hρ₀ t)⟩, hw₁, hD₁, fun F t => (add_zero _).trans (hρ₁ t)⟩)
        z.2 h3 fun F t => (add_zero _).trans (h4 t)
    rw [hr2] at h5
    rw [← sub_add_cancel v (y • w₂)]
    exact add_mem (Submodule.span_mono (range_comp_subset_range _ _) h5)
      (Submodule.smul_mem _ _ (Submodule.subset_span ⟨2, rfl⟩))
  · exact fun j hj => by fin_cases j; exacts [hρ₀ 0, hρ₁ 0, absurd rfl hj]
  · obtain rfl : τ = 0 := hτ
    simp only [add_zero] at hβ hw' hr' hout ho
    simp only [neg_zero, isTimeShift_shift.zero]
    choose A hA using fun j => FurtherTheory.exists_eq_sum_of_det_pos (U0 := slowPaths Y 0)
      (T0 := slowPaths Y 0) hβ hD hw' hp (hw j).1 (hw j).2
    refine FurtherTheory.det_pos_of_eq_sum (U0 := slowPaths Y 0) (T0 := slowPaths Y 0) hβ
      (fun j => (hw' j).1) hp (A := Matrix.of fun i j => A j i) ?_ hA
    have h1 (j : Fin 3) : (⟨![w₀, w₁, w₂] j, (hw j).1⟩ : slowPaths Y 0) =
        A j 0 • ⟨w 0, (hw' 0).1⟩ + A j 1 • ⟨w 1, (hw' 1).1⟩ + A j 2 • ⟨w 2, (hw' 2).1⟩ :=
      Subtype.ext ((hA j).trans (Fin.sum_univ_three fun i => A j i • w i))
    have h2 (j : Fin 3) : ρ 0 ⟨![w₀, w₁, w₂] j, (hw j).1⟩ = A j 2 * ρ 0 ⟨w 2, (hw' 2).1⟩ := by
      have h3 : ρ 0 ⟨w 0, (hw' 0).1⟩ = 0 := hr' 0 (by decide)
      have h4 : ρ 0 ⟨w 1, (hw' 1).1⟩ = 0 := hr' 1 (by decide)
      rw [h1, map_add, map_add, map_smul, map_smul, map_smul, h3, h4, smul_zero, smul_zero,
        add_zero, zero_add, smul_eq_mul]
    have h3 : A 0 2 = 0 := (mul_eq_zero.1 ((h2 0).symm.trans (hρ₀ 0))).resolve_right hout.ne
    have h4 : A 1 2 = 0 := (mul_eq_zero.1 ((h2 1).symm.trans (hρ₁ 0))).resolve_right hout.ne
    have h5 : 0 < A 2 2 := pos_of_mul_neg_left ((h2 2).symm.trans_lt (hneg 0)) hout.le
    have h6 := congrArg L (h1 0)
    have h7 := congrArg L (h1 1)
    simp only [map_add, map_smul, h3, h4, zero_smul, add_zero] at h6 h7
    have h8 := mul_pos h5 (det_pos_of_im_pos ho (hL₀.symm.trans h6) (hL₁.symm.trans h7))
    simp only [Matrix.det_fin_three, Matrix.of_apply, h3, h4]
    linarith

end MonopoleFloer
