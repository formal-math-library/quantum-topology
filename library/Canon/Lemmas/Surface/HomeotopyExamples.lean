/-
Homeomorphisms and isotopies of the plane and of the annulus used to test the mapping class
groups by homeomorphisms, and the angle swept along the edges of a square.
-/
import Canon.Lemmas.Surface.MappingClassExamples
import Canon.Lemmas.Topology.LocalDegreeNormed
import Canon.Lemmas.Manifold.Orientation.HomeomorphDifferential
import Canon.Lemmas.Manifold.Orientation.HomeomorphInterior
import Mathlib.Analysis.Complex.Isometry
import Mathlib.AlgebraicTopology.FundamentalGroupoid.FundamentalGroup

/-!
# Examples for mapping classes of homeomorphisms

* On the plane: a bent shear, which preserves orientation and is not differentiable at the
  origin, the rotations, and complex conjugation, which reverses orientation.
* On the closed annulus `Circle × [0, 1]` with the point `mid = (1, 1/2)`: the loops that go a
  whole number of times around the middle circle, and three comparisons of the angle swept along
  arcs and tracks.  They all come from one fact: the angles swept along the four edges of a
  square mapped to the circle add up to zero (`swept_square`).
-/

open scoped Manifold ContDiff Topology
open Module Set

noncomputable section

namespace Surface.HomeotopyExamples

section General

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S]
  {o : Manifold.Orientation I S}

/-- An orientation-preserving diffeomorphism preserves orientation as a homeomorphism. -/
theorem homeomorphPreserves_of_mem {f : S ≃ₜ S} (hf : f ∈ orientationPreserving o) :
    o.HomeomorphPreserves o f :=
  Manifold.Orientation.homeomorphPreserves_of_forall_preservesAt
    (fun _ _ => hf.1.mdifferentiableAt (by simp)) fun x _ => hf.2.2 x

omit [FiniteDimensional ℝ E] in
/-- An orientation-preserving diffeomorphism fixing the boundary, seen in the group with no
marked point. -/
theorem mem_fixing_of_mem_diffeoGroup {P : Set S} {f : S ≃ₜ S} (hf : f ∈ diffeoGroup o P) :
    f ∈ Homeomorph.fixing (I.boundary S) :=
  hf.1.2

end General

section Plane

/-- The bent shear `z ↦ z + |im z|` of the plane. -/
def bend : ℂ ≃ₜ ℂ where
  toFun z := z + (|z.im| : ℝ)
  invFun z := z - (|z.im| : ℝ)
  left_inv z := by simp
  right_inv z := by simp

/-- The formula for the bent shear. -/
theorem bend_apply (z : ℂ) : bend z = z + (|z.im| : ℝ) := rfl

/-- The bent shear fixes the origin. -/
theorem bend_zero : bend 0 = 0 := by simp [bend_apply]

/-- The bent shear preserves every constant orientation: it is deformed to the identity by
scaling the bend down, through injective maps. -/
theorem bend_preserves (w : Orientation ℝ ℂ (Fin (finrank ℝ ℂ))) :
    (Manifold.Orientation.ofModel 𝓘(ℝ, ℂ) w).HomeomorphPreserves
      (Manifold.Orientation.ofModel 𝓘(ℝ, ℂ) w) bend := by
  refine Manifold.Orientation.homeomorphPreserves_iff_forall_exists_chart.2 fun x _ => ?_
  refine ⟨LinearEquiv.refl ℝ _, univ,
    fun p => p.1 + ((1 - p.2) * |p.1.im| : ℝ) - (x + ((1 - p.2) * |x.im| : ℝ)) + bend x,
    ?_, Filter.univ_mem, (by fun_prop), fun v _ => ?_⟩
  · refine (Manifold.Orientation.reindex_finCongr_self _ _).trans ?_
    exact DFunLike.congr_fun
      (_root_.Orientation.map_refl (R := ℝ) (M := ℂ) (Fin (finrank ℝ ℂ))) _
  · simp only [extChartAt_model_space_eq_id, PartialEquiv.refl_coe, id_eq,
      PartialEquiv.refl_symm]
    refine ⟨by simp [bend_apply], ?_, fun t _ => ⟨fun h => ?_, fun h => by simp [h]⟩⟩
    · simp only [sub_self, zero_mul, Complex.ofReal_zero, add_zero, add_sub_cancel_right]
      rfl
    · have h' : v + ((1 - t) * |v.im| : ℝ) = x + ((1 - t) * |x.im| : ℝ) := by
        rwa [add_eq_right, sub_eq_zero] at h
      have him : v.im = x.im := by simpa using congrArg Complex.im h'
      rw [him] at h'
      exact add_right_cancel h'

/-- The bent shear is not differentiable at the origin. -/
theorem not_differentiableAt_bend : ¬ DifferentiableAt ℝ (bend : ℂ → ℂ) 0 := by
  intro h
  have h1 : DifferentiableAt ℝ (fun t : ℝ => (t : ℂ) * Complex.I) (0 : ℝ) :=
    (Complex.ofRealCLM.differentiableAt.mul_const _)
  have h2 : DifferentiableAt ℝ (fun t : ℝ => (bend ((t : ℂ) * Complex.I)).re) (0 : ℝ) := by
    have h0 : DifferentiableAt ℝ (bend : ℂ → ℂ) (((0 : ℝ) : ℂ) * Complex.I) := by simpa using h
    exact (Complex.reCLM.differentiableAt.comp (0 : ℝ) (h0.comp (0 : ℝ) h1))
  refine not_differentiableAt_abs_zero ?_
  simpa [bend_apply] using h2

/-- Complex conjugation reverses every constant orientation. -/
theorem conj_not_preserves (w : Orientation ℝ ℂ (Fin (finrank ℝ ℂ))) :
    ¬ (Manifold.Orientation.ofModel 𝓘(ℝ, ℂ) w).HomeomorphPreserves
      (Manifold.Orientation.ofModel 𝓘(ℝ, ℂ) w) Complex.conjCLE.toHomeomorph := fun h =>
  not_isOrientationPreservingAt_of_hasFDerivAt_of_det_neg
    ((Complex.conjCLE : ℂ →L[ℝ] ℂ).hasFDerivAt (x := 0))
    (by
      show LinearMap.det Complex.conjAe.toLinearMap < 0
      rw [Complex.det_conjAe]
      norm_num)
    (h.isOrientationPreservingAt 0)

/-- The rotation of the plane by `s` half turns. -/
def turn (s : ℝ) : ℂ ≃ₜ ℂ :=
  (rotation (Circle.exp (Real.pi * s))).toHomeomorph

/-- The formula for the rotation by `s` half turns. -/
theorem turn_apply (s : ℝ) (z : ℂ) : turn s z = Circle.exp (Real.pi * s) * z :=
  rotation_apply _ z

/-- Rotations preserve every constant orientation. -/
theorem turn_preserves (w : Orientation ℝ ℂ (Fin (finrank ℝ ℂ))) (s : ℝ) :
    (Manifold.Orientation.ofModel 𝓘(ℝ, ℂ) w).HomeomorphPreserves
      (Manifold.Orientation.ofModel 𝓘(ℝ, ℂ) w) (turn s) :=
  Manifold.Orientation.homeomorphPreserves_linear w
    (rotation (Circle.exp (Real.pi * s))).toContinuousLinearEquiv (by
      show 0 < LinearMap.det
        ((rotation (Circle.exp (Real.pi * s))).toLinearEquiv : ℂ →ₗ[ℝ] ℂ)
      rw [det_rotation]
      exact one_pos)

/-- The rotation by one half turn is the negation. -/
theorem turn_one_apply (z : ℂ) : turn 1 z = -z := by
  simp [turn_apply, Circle.coe_exp, Complex.exp_pi_mul_I]

/-- No half turn is the identity. -/
theorem turn_zero : turn 0 = 1 := by
  ext z
  simp [turn_apply]

end Plane

section Square

/-- The angles swept along the four edges of a square mapped to the circle add up to zero: if
`a` and `b` lift the map on the bottom and top edges and `c` and `d` on the left and right
edges, then `b 1 - b 0 - (a 1 - a 0) = d 1 - d 0 - (c 1 - c 0)`. -/
theorem swept_square (G : C(ℝ × ℝ, Circle)) {a b c d : ℝ → ℝ} (ha : Continuous a)
    (hb : Continuous b) (hc : Continuous c) (hd : Continuous d)
    (ea : ∀ r, G (r, 0) = Circle.exp (a r)) (eb : ∀ r, G (r, 1) = Circle.exp (b r))
    (ec : ∀ s, G (0, s) = Circle.exp (c s)) (ed : ∀ s, G (1, s) = Circle.exp (d s)) :
    b 1 - b 0 - (a 1 - a 0) = d 1 - d 0 - (c 1 - c 0) := by
  obtain ⟨e₀, he₀⟩ := Circle.exp_surjective (G (0, 0))
  obtain ⟨L, ⟨-, hL⟩, -⟩ := Circle.isCoveringMap_exp.existsUnique_continuousMap_lifts
    G (0 : ℝ × ℝ) e₀ he₀
  have hL' : ∀ q, Circle.exp (L q) = G q := fun q => congrFun hL q
  have hLc : Continuous L := L.continuous
  obtain ⟨i, hi⟩ := Circle.exists_int_of_exp_eq (F := fun r => L (r, 0)) (G := a) (by fun_prop)
    ha fun r => by rw [hL', ea]
  obtain ⟨j, hj⟩ := Circle.exists_int_of_exp_eq (F := fun r => L (r, 1)) (G := b) (by fun_prop)
    hb fun r => by rw [hL', eb]
  obtain ⟨k, hk⟩ := Circle.exists_int_of_exp_eq (F := fun s => L (0, s)) (G := c) (by fun_prop)
    hc fun s => by rw [hL', ec]
  obtain ⟨l, hl⟩ := Circle.exists_int_of_exp_eq (F := fun s => L (1, s)) (G := d) (by fun_prop)
    hd fun s => by rw [hL', ed]
  linarith [hi 0, hi 1, hj 0, hj 1, hk 0, hk 1, hl 0, hl 1]

/-- Every continuous map of the line to the circle has a lift to the line. -/
theorem exists_lift (G : C(ℝ, Circle)) :
    ∃ a : ℝ → ℝ, Continuous a ∧ ∀ r, G r = Circle.exp (a r) := by
  obtain ⟨e₀, he₀⟩ := Circle.exp_surjective (G 0)
  obtain ⟨L, ⟨-, hL⟩, -⟩ := Circle.isCoveringMap_exp.existsUnique_continuousMap_lifts
    G (0 : ℝ) e₀ he₀
  exact ⟨L, L.continuous, fun r => (congrFun hL r).symm⟩

end Square

section Annulus

open Surface.AnnulusSpin

/-- The point of the middle circle of the annulus with circle coordinate `1`. -/
def mid : Circle × Icc (0 : ℝ) 1 := (1, ⟨1 / 2, by norm_num, by norm_num⟩)

/-- The boundary point of the annulus below `mid`. -/
def foot : Circle × Icc (0 : ℝ) 1 := (1, ⊥)

/-- The foot lies on the boundary. -/
theorem foot_mem_boundary :
    foot ∈ ((𝓡 1).prod (𝓡∂ 1)).boundary (Circle × Icc (0 : ℝ) 1) := by
  rw [boundary_product]
  exact ⟨mem_univ _, Or.inl rfl⟩

/-- The set of marked points with one root of unity is the middle point alone. -/
theorem marked_one : marked 1 = {mid} := by
  ext p
  constructor
  · rintro ⟨h1, h2⟩
    exact Prod.ext (by simpa [mid] using h1) (Subtype.ext h2)
  · rintro rfl
    exact ⟨one_pow 1, rfl⟩

/-- The loop at the middle point that goes `k` times around the middle circle. -/
def coreLoop (k : ℤ) : Path mid mid where
  toFun r := (Circle.exp (2 * Real.pi * k * r), mid.2)
  continuous_toFun := by fun_prop
  source' := by simp [mid]
  target' := by
    refine Prod.ext ?_ rfl
    change Circle.exp (2 * Real.pi * k * (1 : unitInterval)) = 1
    rw [Icc.coe_one, mul_one, mul_comm (2 * Real.pi), Circle.exp_int_mul_two_pi]

/-- The formula for the loops around the middle circle. -/
theorem coreLoop_apply (k : ℤ) (r : unitInterval) :
    coreLoop k r = (Circle.exp (2 * Real.pi * k * r), mid.2) := rfl

/-- The height on the arc from the foot to the middle point. -/
def height (s : ℝ) : Icc (0 : ℝ) 1 :=
  ⟨(projIcc (0 : ℝ) 1 zero_le_one s : ℝ) / 2,
    div_nonneg (projIcc (0 : ℝ) 1 zero_le_one s).2.1 zero_le_two,
    (div_le_one two_pos).2 ((projIcc (0 : ℝ) 1 zero_le_one s).2.2.trans one_le_two)⟩

/-- The arc from the foot to the middle point. -/
def arc (s : ℝ) : Circle × Icc (0 : ℝ) 1 := (1, height s)

/-- The arc is continuous. -/
theorem continuous_arc : Continuous arc :=
  continuous_const.prodMk
    ((continuous_subtype_val.comp continuous_projIcc).div_const 2 |>.subtype_mk _)

/-- The arc starts at the foot. -/
theorem arc_zero : arc 0 = foot := by
  refine Prod.ext rfl (Subtype.ext ?_)
  simp [arc, height, foot]

/-- The arc ends at the middle point. -/
theorem arc_one : arc 1 = mid := by
  refine Prod.ext rfl (Subtype.ext ?_)
  simp [arc, height, mid]

/-- Under a homotopy that starts at the identity and fixes the foot, the middle point sweeps the
same angle as the image of the arc at the end. -/
theorem track_eq_arc {G : unitInterval × (Circle × Icc (0 : ℝ) 1) → Circle × Icc (0 : ℝ) 1}
    (hG : Continuous G) (h0 : ∀ p, G (0, p) = p) (hfoot : ∀ r, G (r, foot) = foot)
    {b d : ℝ → ℝ} (hb : Continuous b) (hd : Continuous d)
    (eb : ∀ r, (G (projIcc 0 1 zero_le_one r, mid)).1 = Circle.exp (b r))
    (ed : ∀ s, (G (1, arc s)).1 = Circle.exp (d s)) : b 1 - b 0 = d 1 - d 0 := by
  have h := swept_square ⟨fun q => (G (projIcc 0 1 zero_le_one q.1, arc q.2)).1,
    continuous_fst.comp (hG.comp ((continuous_projIcc.comp continuous_fst).prodMk
      (continuous_arc.comp continuous_snd)))⟩
    (a := fun _ => 0) (c := fun _ => 0) continuous_const hb continuous_const hd
    (fun r => by simp only [ContinuousMap.coe_mk, arc_zero, hfoot]; simp [foot])
    (fun r => by simpa [arc_one] using eb r)
    (fun s => by
      simp [h0, arc])
    (fun s => by
      have hz : projIcc (0 : ℝ) 1 zero_le_one 1 = (1 : unitInterval) := projIcc_right _
      simpa [hz] using ed s)
  linarith

/-- Under a homotopy that fixes the foot and the middle point, the angle swept along the arc does
not change; at a fibrewise rotation by the angle `φ` it is `φ (1/2) - φ 0`. -/
theorem arc_eq_of_homotopy
    {G : unitInterval × (Circle × Icc (0 : ℝ) 1) → Circle × Icc (0 : ℝ) 1}
    (hG : Continuous G) (hfoot : ∀ r, G (r, foot) = foot) (hmid : ∀ r, G (r, mid) = mid)
    {φ : C(ℝ, ℝ)} (h1 : ∀ p, G (1, p) = AnnulusSpin.rotation φ p) {c : ℝ → ℝ}
    (hc : Continuous c) (ec : ∀ s, (G (0, arc s)).1 = Circle.exp (c s)) :
    c 1 - c 0 = φ (1 / 2) - φ 0 := by
  have h := swept_square ⟨fun q => (G (projIcc 0 1 zero_le_one q.1, arc q.2)).1,
    continuous_fst.comp (hG.comp ((continuous_projIcc.comp continuous_fst).prodMk
      (continuous_arc.comp continuous_snd)))⟩
    (a := fun _ => 0) (b := fun _ => 0) (d := fun s => φ (height s)) continuous_const
    continuous_const hc (φ.continuous.comp (continuous_subtype_val.comp
      (continuous_snd.comp continuous_arc)))
    (fun r => by simp only [ContinuousMap.coe_mk, arc_zero, hfoot]; simp [foot])
    (fun r => by simp only [ContinuousMap.coe_mk, arc_one, hmid]; simp [mid])
    (fun s => by
      have hz : projIcc (0 : ℝ) 1 zero_le_one 0 = (0 : unitInterval) := projIcc_left _
      simpa [hz] using ec s)
    (fun s => by
      simp [h1, AnnulusSpin.rotation_apply, arc])
  have e1 : (height 1 : ℝ) = 1 / 2 := by simp [height]
  have e0 : (height 0 : ℝ) = 0 := by simp [height]
  simp only [e1, e0] at h
  linarith

/-- A loop homotopic to the loop going `k` times around the middle circle sweeps `k` full
turns. -/
theorem track_eq_of_homotopic {q : Path mid mid} {k : ℤ} (h : q.Homotopic (coreLoop k))
    {b : ℝ → ℝ} (hb : Continuous b)
    (eb : ∀ r, (q (projIcc 0 1 zero_le_one r)).1 = Circle.exp (b r)) :
    b 1 - b 0 = 2 * Real.pi * k := by
  obtain ⟨K⟩ := h
  have hsq := swept_square ⟨fun u => (K (projIcc 0 1 zero_le_one u.1,
      projIcc 0 1 zero_le_one u.2)).1,
    continuous_fst.comp (K.continuous.comp ((continuous_projIcc.comp continuous_fst).prodMk
      (continuous_projIcc.comp continuous_snd)))⟩
    (a := fun _ => 0) (b := fun _ => 0) (c := b)
    (d := fun r => 2 * Real.pi * k * (projIcc (0 : ℝ) 1 zero_le_one r : ℝ))
    continuous_const continuous_const hb (by fun_prop)
    (fun r => by
      simp [mid])
    (fun r => by
      simp [mid])
    (fun s => by
      have hz : projIcc (0 : ℝ) 1 zero_le_one 0 = (0 : unitInterval) := projIcc_left _
      simpa [hz] using eb s)
    (fun s => by
      simp [coreLoop_apply])
  simp at hsq
  linarith

/-- The spin by a whole number of turns, with its angle function. -/
theorem spin_eq_rotation (m : ℤ) :
    spin (m : ℝ) = AnnulusSpin.rotation
      ⟨fun t => 2 * Real.pi * m * bump t, continuous_const.mul contDiff_bump.continuous⟩ :=
  rfl

/-- The spins by the times `t · m` start at the identity. -/
theorem spin_zero : spin 0 = 1 := by
  ext p <;> simp [spin_apply]

end Annulus

end Surface.HomeotopyExamples
