/-
The doubled tetrahedron with two ideal vertices has the homotopy type of the 2-sphere.
-/
import Canon.Lemmas.TuraevViro.GluedTetrahedra
import Canon.Lemmas.Topology.SimplexBall
import Canon.Lemmas.SingularHomology.SphereHomology
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Topology.Homotopy.Equiv
import Mathlib.Topology.Maps.Proper.Basic

/-!
# The doubled tetrahedron with two ideal vertices

Two tetrahedra glued along their whole boundaries form a 3-sphere.  When the corners at the
vertices `0` and `1` are cut off, what is left is the 3-sphere minus two open balls, a thickened
2-sphere.  This file proves that the space of this gluing is connected and homotopy equivalent to
the 2-sphere, so that its homology with coefficients `ℤ/2` has dimension `1` in degree `2` and
vanishes in degree `1`.

The doubled tetrahedron with the corner at the vertex `0` alone cut off is a closed 3-ball
(`SimplexBall.exists_map_truncated_double`), in which the vertex `1` is an interior point `q`.
Pushing the corner at the vertex `1` away from that vertex, onto the cut `x 1 = 2 / 3`, retracts
the ball minus `q` onto the space with both corners cut off; and the ball minus an interior point
has the homotopy type of its boundary sphere.
-/

open Set Metric

namespace TuraevViro

namespace ThickenedSphere

open SimplexBall

/-- The vertices `0` and `1` of a tetrahedron, those that are cut off. -/
def twoIdeal (a : Fin 4) : Prop := a = 0 ∨ a = 1

/-! ### Pushing the corner at the vertex `1` onto its cut -/

/-- The factor by which the push moves a point away from the vertex `1`: it is `1` below the cut
`x 1 = 2 / 3`. -/
noncomputable def radScale (x : Fin 4 → ℝ) : ℝ := (1 / 3) / min (1 / 3) (1 - x 1)

/-- The push away from the vertex `1`: a point `x` with `x 1 ≥ 2 / 3` other than the vertex is
moved along the ray from the vertex through `x` to the cut `x 1 = 2 / 3`, and the other points
are not moved. -/
noncomputable def rad (x : Fin 4 → ℝ) : Fin 4 → ℝ :=
  fun a => (if a = 1 then 1 else 0) + radScale x * (x a - if a = 1 then 1 else 0)

theorem radScale_of_le {x : Fin 4 → ℝ} (h : x 1 ≤ 2 / 3) : radScale x = 1 := by
  rw [radScale, min_eq_left (by linarith)]
  norm_num

theorem radScale_of_ge {x : Fin 4 → ℝ} (h : 2 / 3 ≤ x 1) : radScale x = (1 / 3) / (1 - x 1) := by
  rw [radScale, min_eq_right (by linarith)]

theorem rad_of_le {x : Fin 4 → ℝ} (h : x 1 ≤ 2 / 3) : rad x = x := by
  funext a
  rw [rad, radScale_of_le h]
  ring

theorem rad_apply_of_ne {x : Fin 4 → ℝ} {a : Fin 4} (ha : a ≠ 1) : rad x a = radScale x * x a := by
  rw [rad, if_neg ha]
  ring

theorem rad_apply_one (x : Fin 4 → ℝ) : rad x 1 = 1 - radScale x * (1 - x 1) := by
  rw [rad, if_pos rfl]
  ring

theorem radScale_nonneg {x : Fin 4 → ℝ} (h : x 1 ≤ 1) : 0 ≤ radScale x :=
  div_nonneg (by norm_num) (le_min (by norm_num) (by linarith))

/-- A vanishing coordinate of a point of the simplex is not changed by the push. -/
theorem rad_apply_eq_zero {x : Fin 4 → ℝ} {a : Fin 4} (h : x a = 0) : rad x a = 0 := by
  by_cases ha : a = 1
  · subst ha
    rw [rad_apply_one, radScale_of_le (by rw [h]; norm_num), h]
    ring
  · rw [rad_apply_of_ne ha, h, mul_zero]

/-- After the push the coordinate at the vertex `1` is at most `2 / 3`, except at the vertex. -/
theorem rad_apply_one_le {x : Fin 4 → ℝ} (h : x 1 < 1) : rad x 1 ≤ 2 / 3 := by
  rcases le_total (x 1) (2 / 3) with h1 | h1
  · rw [rad_of_le h1]
    exact h1
  · rw [rad_apply_one, radScale_of_ge h1, div_mul_cancel₀ _ (by linarith)]
    norm_num

/-- The push maps the simplex with the corner at `0` cut off to itself. -/
theorem rad_mem {x : Fin 4 → ℝ} (hx : x ∈ truncatedSimplex) : rad x ∈ truncatedSimplex := by
  obtain ⟨h0, h1, h2, h3, hs, ht⟩ := truncatedSimplex_coords hx
  rcases le_total (x 1) (2 / 3) with h | h
  · rw [rad_of_le h]
    exact hx
  · have hx1 : x 1 ≤ 1 := by linarith
    have hsc := radScale_nonneg hx1
    refine ⟨⟨fun a => ?_, ?_⟩, ?_⟩
    · by_cases ha : a = 1
      · subst ha
        rw [rad_apply_one]
        rcases eq_or_lt_of_le hx1 with h' | h'
        · rw [h']
          norm_num
        · rw [radScale_of_ge h, div_mul_cancel₀ _ (by linarith)]
          norm_num
      · rw [rad_apply_of_ne ha]
        exact mul_nonneg hsc (hx.1.1 a)
    · rw [Fin.sum_univ_four, rad_apply_of_ne (by decide : (0 : Fin 4) ≠ 1), rad_apply_one,
        rad_apply_of_ne (by decide : (2 : Fin 4) ≠ 1),
        rad_apply_of_ne (by decide : (3 : Fin 4) ≠ 1)]
      have : x 0 + x 2 + x 3 = 1 - x 1 := by linarith
      linear_combination radScale x * this
    · rw [rad_apply_of_ne (by decide : (0 : Fin 4) ≠ 1)]
      rcases eq_or_lt_of_le hx1 with h' | h'
      · have : x 0 = 0 := by linarith
        rw [this, mul_zero]
        norm_num
      · rw [radScale_of_ge h, div_mul_eq_mul_div, div_le_iff₀ (by linarith)]
        nlinarith

/-- The push is continuous away from the vertex `1`. -/
theorem continuousAt_rad {x : Fin 4 → ℝ} (h : x 1 ≠ 1) : ContinuousAt rad x := by
  have hmin : min (1 / 3 : ℝ) (1 - x 1) ≠ 0 := by
    intro h0
    rcases min_choice (1 / 3 : ℝ) (1 - x 1) with h' | h'
    · rw [h'] at h0
      norm_num at h0
    · rw [h'] at h0
      exact h (by linarith)
  have hsc : ContinuousAt radScale x :=
    continuousAt_const.div
      (continuousAt_const.min (continuousAt_const.sub (continuous_apply 1).continuousAt)) hmin
  refine continuousAt_pi.2 fun a => ?_
  have h1 : ContinuousAt (fun y : Fin 4 → ℝ => y a - if a = 1 then 1 else 0) x :=
    (continuous_apply a).continuousAt.sub continuousAt_const
  exact continuousAt_const.add (hsc.mul h1)

/-! ### The ball, its interior point and the retraction -/

/-- The vertex `1` as a point of the simplex with the corner at `0` cut off. -/
noncomputable def vertexOne : truncatedSimplex :=
  ⟨Pi.single 1 1, single_mem_stdSimplex ℝ 1, by
    rw [Pi.single_eq_of_ne (by decide)]
    norm_num⟩

theorem vertexOne_apply_one : vertexOne.1 1 = 1 := by simp [vertexOne]

theorem vertexOne_apply_zero : vertexOne.1 0 = 0 := by simp [vertexOne]

theorem eq_vertexOne_iff (x : truncatedSimplex) : x = vertexOne ↔ x.1 1 = 1 := by
  constructor
  · rintro rfl
    exact vertexOne_apply_one
  · intro h
    obtain ⟨h0, h1, h2, h3, hs, -⟩ := truncatedSimplex_coords x.2
    refine Subtype.ext (funext fun a => ?_)
    have e0 : x.1 0 = 0 := by linarith
    have e2 : x.1 2 = 0 := by linarith
    have e3 : x.1 3 = 0 := by linarith
    fin_cases a <;> simp [vertexOne, h, e0, e2, e3]

/-- The push as a map of the simplex with the corner at `0` cut off. -/
noncomputable def radS (x : truncatedSimplex) : truncatedSimplex := ⟨rad x.1, rad_mem x.2⟩

theorem isCompact_truncatedSimplex : IsCompact truncatedSimplex := by
  have : truncatedSimplex = stdSimplex ℝ (Fin 4) ∩ {x | x 0 ≤ 2 / 3} := rfl
  rw [this]
  exact (isCompact_stdSimplex ℝ (Fin 4)).inter_right
    (isClosed_le (continuous_apply 0) continuous_const)

section Ball

variable {Φ : truncatedSimplex → Bool → EuclideanSpace ℝ (Fin 3)}

/-- The retraction of the ball minus the point of the vertex `1`: the point `Φ x b` is sent to
`Φ (rad x) b`. -/
noncomputable def retraction (Φ : truncatedSimplex → Bool → EuclideanSpace ℝ (Fin 3))
    (v : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  open Classical in
  if h : ∃ x b, Φ x b = v then Φ (radS h.choose) h.choose_spec.choose else v

variable (hc : ∀ b, Continuous fun x => Φ x b)
  (hr : ∀ v, v ∈ closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1 ↔ ∃ x b, Φ x b = v)
  (hi : ∀ x y b b', Φ x b = Φ y b' ↔ x = y ∧ (b = b' ∨ ∃ a, x.1 a = 0))
  (hs : ∀ x b, ‖Φ x b‖ = 1 ↔ x.1 0 = 2 / 3)

include hi in
theorem retraction_apply (x : truncatedSimplex) (b : Bool) :
    retraction Φ (Φ x b) = Φ (radS x) b := by
  have h : ∃ y b', Φ y b' = Φ x b := ⟨x, b, rfl⟩
  rw [retraction, dif_pos h]
  obtain ⟨hxy, hb⟩ := (hi _ _ _ _).1 h.choose_spec.choose_spec
  rw [hi]
  refine ⟨by rw [hxy], ?_⟩
  rcases hb with hb | ⟨a, ha⟩
  · exact Or.inl hb
  · exact Or.inr ⟨a, rad_apply_eq_zero ha⟩

include hi in
theorem map_eq_map_vertexOne_iff (x : truncatedSimplex) (b : Bool) :
    Φ x b = Φ vertexOne false ↔ x = vertexOne := by
  rw [hi]
  refine ⟨And.left, fun h => ⟨h, Or.inr ⟨0, ?_⟩⟩⟩
  rw [h]
  exact vertexOne_apply_zero

include hr hs in
theorem norm_map_vertexOne_lt : ‖Φ vertexOne false‖ < 1 := by
  have h1 : ‖Φ vertexOne false‖ ≤ 1 := by
    simpa using (hr _).2 ⟨vertexOne, false, rfl⟩
  refine lt_of_le_of_ne h1 fun h => ?_
  have h2 := (hs _ _).1 h
  rw [vertexOne_apply_zero] at h2
  norm_num at h2

include hc hr hi in
/-- The retraction is continuous on the ball minus the point of the vertex `1`. -/
theorem continuousOn_retraction :
    ContinuousOn (fun v : closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1 => retraction Φ v.1)
      {v | v.1 ≠ Φ vertexOne false} := by
  have := isCompact_iff_compactSpace.1 isCompact_truncatedSimplex
  let π : truncatedSimplex × Bool → closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1 :=
    fun p => ⟨Φ p.1 p.2, (hr _).2 ⟨_, _, rfl⟩⟩
  have hπc : Continuous π :=
    Continuous.subtype_mk (continuous_prod_of_discrete_right.2 hc) _
  have hπs : Function.Surjective π := fun v => by
    obtain ⟨x, b, h⟩ := (hr v.1).1 v.2
    exact ⟨(x, b), Subtype.ext h⟩
  have hq := Topology.IsQuotientMap.of_surjective_continuous hπs hπc
  have hopen : IsOpen {v : closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1 |
      v.1 ≠ Φ vertexOne false} :=
    isOpen_ne_fun continuous_subtype_val continuous_const
  rw [hq.continuousOn_isOpen_iff hopen]
  intro p hp
  have hp1 : p.1.1 1 ≠ 1 := fun h =>
    hp ((map_eq_map_vertexOne_iff hi p.1 p.2).2 ((eq_vertexOne_iff p.1).2 h))
  apply ContinuousAt.continuousWithinAt
  have hev : (fun p' : truncatedSimplex × Bool => Φ (radS p'.1) p.2) =ᶠ[nhds p]
      ((fun v : closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1 => retraction Φ v.1) ∘ π) := by
    filter_upwards [((isOpen_discrete {p.2}).preimage continuous_snd).mem_nhds
      (Set.mem_singleton _)] with p' hp'
    have hp'' : p'.2 = p.2 := hp'
    simp only [Function.comp_apply, π]
    rw [retraction_apply hi, hp'']
  refine ContinuousAt.congr ?_ hev
  have hrad : ContinuousAt radS p.1 := by
    rw [Topology.IsInducing.subtypeVal.continuousAt_iff]
    exact (continuousAt_rad hp1).comp continuous_subtype_val.continuousAt
  exact ((hc p.2).continuousAt).comp (hrad.comp continuous_fst.continuousAt)

/-! ### The ball minus an interior point and its boundary sphere -/

theorem norm_inv_norm_smul {w : EuclideanSpace ℝ (Fin 3)} (hw : w ≠ 0) : ‖‖w‖⁻¹ • w‖ = 1 := by
  rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 hw)]

/-- The segment from a point `v` of the ball other than an interior point `q` to the point of the
unit sphere in the direction of `v - q` does not pass through `q`. -/
theorem segment_ne {q v : EuclideanSpace ℝ (Fin 3)} (hq : ‖q‖ < 1) (hv : v ≠ q) {t : ℝ}
    (h0 : 0 ≤ t) (h1 : t ≤ 1) : t • v + (1 - t) • (‖v - q‖⁻¹ • (v - q)) ≠ q := by
  intro h
  have e : t • (v - q) + (1 - t) • (‖v - q‖⁻¹ • (v - q) - q) = 0 := by
    have : t • (v - q) + (1 - t) • (‖v - q‖⁻¹ • (v - q) - q) =
        (t • v + (1 - t) • (‖v - q‖⁻¹ • (v - q))) - q := by module
    rw [this, h, sub_self]
  have hd : 0 < ‖v - q‖ := norm_pos_iff.2 (sub_ne_zero.2 hv)
  obtain ⟨d, hdv⟩ : ∃ d, d = v - q := ⟨_, rfl⟩
  rw [← hdv] at e hd
  have e2 : t * ‖d‖ ^ 2 + (1 - t) * (‖d‖⁻¹ * ‖d‖ ^ 2 - inner ℝ q d) = 0 := by
    have := congrArg (fun y => inner ℝ y d) e
    simpa [inner_add_left, real_inner_smul_left, inner_sub_left,
      real_inner_self_eq_norm_sq] using this
  have hqd : inner ℝ q d < ‖d‖ :=
    lt_of_le_of_lt (real_inner_le_norm q d) (by nlinarith)
  have e3 : ‖d‖⁻¹ * ‖d‖ ^ 2 = ‖d‖ := by
    field_simp
  rw [e3] at e2
  rcases eq_or_lt_of_le h0 with ht | ht
  · rw [← ht] at e2
    linarith
  · nlinarith [mul_pos ht (pow_pos hd 2), mul_nonneg (sub_nonneg.2 h1) (sub_nonneg.2 hqd.le)]

/-- The image of the simplex with both corners cut off: the points `Φ x b` with `x 1 ≤ 2 / 3`. -/
def shell (Φ : truncatedSimplex → Bool → EuclideanSpace ℝ (Fin 3)) :
    Set (EuclideanSpace ℝ (Fin 3)) :=
  {v | ∃ (x : truncatedSimplex) (b : Bool), x.1 1 ≤ 2 / 3 ∧ Φ x b = v}

include hr in
theorem shell_subset_closedBall : shell Φ ⊆ closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1 := by
  rintro v ⟨x, b, -, rfl⟩
  exact (hr _).2 ⟨x, b, rfl⟩

include hi in
theorem ne_of_mem_shell {v : EuclideanSpace ℝ (Fin 3)} (hv : v ∈ shell Φ) :
    v ≠ Φ vertexOne false := by
  obtain ⟨x, b, hx, rfl⟩ := hv
  intro h
  have := (eq_vertexOne_iff x).1 ((map_eq_map_vertexOne_iff hi x b).1 h)
  rw [this] at hx
  norm_num at hx

include hr hs in
theorem mem_shell_of_norm_eq_one {z : EuclideanSpace ℝ (Fin 3)} (hz : ‖z‖ = 1) : z ∈ shell Φ := by
  obtain ⟨x, b, rfl⟩ := (hr z).1 (by simp [hz])
  have h0 := (hs x b).1 hz
  obtain ⟨-, h1, h2, h3, hsum, -⟩ := truncatedSimplex_coords x.2
  exact ⟨x, b, by linarith, rfl⟩

include hi in
theorem retraction_of_mem_shell {v : EuclideanSpace ℝ (Fin 3)} (hv : v ∈ shell Φ) :
    retraction Φ v = v := by
  obtain ⟨x, b, hx, rfl⟩ := hv
  rw [retraction_apply hi]
  exact congrArg (fun y => Φ y b) (Subtype.ext (rad_of_le hx))

include hr hi in
theorem retraction_mem_shell {v : EuclideanSpace ℝ (Fin 3)}
    (hv : v ∈ closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1) (hne : v ≠ Φ vertexOne false) :
    retraction Φ v ∈ shell Φ := by
  obtain ⟨x, b, rfl⟩ := (hr v).1 hv
  rw [retraction_apply hi]
  have hx1 : x.1 1 ≠ 1 := fun h =>
    hne ((map_eq_map_vertexOne_iff hi x b).2 ((eq_vertexOne_iff x).2 h))
  obtain ⟨h0, -, h2, h3, hsum, -⟩ := truncatedSimplex_coords x.2
  exact ⟨radS x, b, rad_apply_one_le (lt_of_le_of_ne (by linarith) hx1), rfl⟩

include hc hr hi hs in
/-- The image of the simplex with both corners cut off has the homotopy type of the unit sphere:
it contains the sphere, and the ball minus the point of the vertex `1` retracts onto it. -/
theorem nonempty_homotopyEquiv_shell :
    Nonempty (ContinuousMap.HomotopyEquiv (shell Φ)
      (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)) := by
  have hq := norm_map_vertexOne_lt hr hs
  set q := Φ vertexOne false with hqdef
  have hne : ∀ v : shell Φ, v.1 - q ≠ 0 := fun v => sub_ne_zero.2 (ne_of_mem_shell hi v.2)
  have hncont : Continuous fun v : shell Φ => ‖v.1 - q‖⁻¹ • (v.1 - q) :=
    ((continuous_subtype_val.sub continuous_const).norm.inv₀
      fun v => norm_ne_zero_iff.2 (hne v)).smul (continuous_subtype_val.sub continuous_const)
  have hfmem : ∀ v : shell Φ,
      ‖v.1 - q‖⁻¹ • (v.1 - q) ∈ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 := fun v => by
    rw [mem_sphere_zero_iff_norm]
    exact norm_inv_norm_smul (hne v)
  have hgmem : ∀ z : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1, z.1 ∈ shell Φ := fun z =>
    mem_shell_of_norm_eq_one hr hs (mem_sphere_zero_iff_norm.1 z.2)
  let f : C(shell Φ, sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
    ⟨fun v => ⟨_, hfmem v⟩, hncont.subtype_mk hfmem⟩
  let g : C(sphere (0 : EuclideanSpace ℝ (Fin 3)) 1, shell Φ) :=
    ⟨fun z => ⟨z.1, hgmem z⟩, continuous_subtype_val.subtype_mk hgmem⟩
  have hball : ∀ (p : unitInterval × shell Φ),
      (p.1 : ℝ) • p.2.1 + (1 - (p.1 : ℝ)) • (‖p.2.1 - q‖⁻¹ • (p.2.1 - q)) ∈
        closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1 := fun p =>
    convex_closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1 (shell_subset_closedBall hr p.2.2)
      (by
        rw [mem_closedBall_zero_iff, norm_inv_norm_smul (hne p.2)])
      p.1.2.1 (sub_nonneg.2 p.1.2.2) (by ring)
  have hseg : ∀ (p : unitInterval × shell Φ),
      (p.1 : ℝ) • p.2.1 + (1 - (p.1 : ℝ)) • (‖p.2.1 - q‖⁻¹ • (p.2.1 - q)) ≠ q := fun p =>
    segment_ne hq (ne_of_mem_shell hi p.2.2) p.1.2.1 p.1.2.2
  have hLc : Continuous fun p : unitInterval × shell Φ =>
      (⟨(p.1 : ℝ) • p.2.1 + (1 - (p.1 : ℝ)) • (‖p.2.1 - q‖⁻¹ • (p.2.1 - q)), hball p⟩ :
        closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1) := by
    refine Continuous.subtype_mk ?_ _
    exact ((continuous_subtype_val.comp continuous_fst).smul
      (continuous_subtype_val.comp continuous_snd)).add
      ((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).smul
        (hncont.comp continuous_snd))
  have hHc := (continuousOn_retraction hc hr hi).comp_continuous hLc hseg
  have hHmem : ∀ p : unitInterval × shell Φ, retraction Φ
      ((p.1 : ℝ) • p.2.1 + (1 - (p.1 : ℝ)) • (‖p.2.1 - q‖⁻¹ • (p.2.1 - q))) ∈ shell Φ :=
    fun p => retraction_mem_shell hr hi (hball p) (hseg p)
  have hK0 : ∀ p : unitInterval × sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
      p.2.1 - (1 - (p.1 : ℝ)) • q ≠ 0 := fun p h => by
    have h1 : ‖p.2.1‖ = 1 := mem_sphere_zero_iff_norm.1 p.2.2
    rw [sub_eq_zero.1 h, norm_smul, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.2 p.1.2.2)] at h1
    nlinarith [p.1.2.1, norm_nonneg q]
  have hKmem : ∀ p : unitInterval × sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
      ‖p.2.1 - (1 - (p.1 : ℝ)) • q‖⁻¹ • (p.2.1 - (1 - (p.1 : ℝ)) • q) ∈
        sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 := fun p => by
    rw [mem_sphere_zero_iff_norm]
    exact norm_inv_norm_smul (hK0 p)
  have hKc : Continuous fun p : unitInterval × sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 =>
      ‖p.2.1 - (1 - (p.1 : ℝ)) • q‖⁻¹ • (p.2.1 - (1 - (p.1 : ℝ)) • q) := by
    have hc1 : Continuous fun p : unitInterval × sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 =>
        p.2.1 - (1 - (p.1 : ℝ)) • q :=
      (continuous_subtype_val.comp continuous_snd).sub
        ((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).smul
          continuous_const)
    exact (hc1.norm.inv₀ fun p => norm_ne_zero_iff.2 (hK0 p)).smul hc1
  refine ⟨⟨f, g, ⟨⟨⟨fun p => ⟨_, hHmem p⟩, hHc.subtype_mk hHmem⟩, fun v => ?_, fun v => ?_⟩⟩,
    ⟨⟨⟨fun p => ⟨_, hKmem p⟩, hKc.subtype_mk hKmem⟩, fun z => ?_, fun z => ?_⟩⟩⟩⟩
  · refine Subtype.ext ?_
    simp only [ContinuousMap.coe_mk, Set.Icc.coe_zero, zero_smul, sub_zero, one_smul, zero_add,
      ContinuousMap.comp_apply, f, g]
    exact retraction_of_mem_shell hi (hgmem ⟨_, hfmem v⟩)
  · refine Subtype.ext ?_
    simp only [Set.Icc.coe_one, one_smul, sub_self, zero_smul, add_zero,
      ContinuousMap.id_apply]
    exact retraction_of_mem_shell hi v.2
  · refine Subtype.ext ?_
    simp only [ContinuousMap.coe_mk, Set.Icc.coe_zero, sub_zero, one_smul,
      ContinuousMap.comp_apply, f, g]
  · refine Subtype.ext ?_
    have h1 : ‖z.1‖ = 1 := mem_sphere_zero_iff_norm.1 z.2
    simp only [Set.Icc.coe_one, sub_self, zero_smul, sub_zero, ContinuousMap.id_apply, h1,
      inv_one, one_smul]

/-! ### The space of the gluing -/

/-- The space of the doubled tetrahedron with the corners at the vertices `0` and `1` cut off. -/
abbrev Space : Type :=
  GluedSpace (Equiv.prodComm (Fin 4) Bool) (fun _ => 1) fun _ : Bool => twoIdeal

instance : CompactSpace Space := by
  have hcl : IsClosed (truncatedTetrahedron twoIdeal) := by
    have : truncatedTetrahedron twoIdeal =
        stdSimplex ℝ (Fin 4) ∩ ⋂ a, ⋂ (_ : twoIdeal a), {x | x a ≤ 2 / 3} := by
      ext x
      simp [truncatedTetrahedron]
    rw [this]
    exact (isClosed_stdSimplex ℝ (Fin 4)).inter
      (isClosed_iInter fun a => isClosed_iInter fun _ => isClosed_le (continuous_apply a)
        continuous_const)
  have : CompactSpace (truncatedTetrahedron twoIdeal) :=
    isCompact_iff_compactSpace.1
      ((isCompact_stdSimplex ℝ (Fin 4)).of_isClosed_subset hcl fun _ hx => hx.1)
  have : CompactSpace (Σ t : Bool, truncatedTetrahedron ((fun _ : Bool => twoIdeal) t)) :=
    inferInstance
  exact Quot.compactSpace

include hc hi in
/-- The space of the doubled tetrahedron with two corners cut off is homeomorphic to the image of
the simplex with both corners cut off. -/
theorem nonempty_homeomorph_shell : Nonempty (Space ≃ₜ shell Φ) := by
  have hmem : ∀ p : Σ _ : Bool, truncatedTetrahedron twoIdeal,
      p.2.1 ∈ truncatedSimplex := fun p => ⟨p.2.2.1, p.2.2.2 0 (Or.inl rfl)⟩
  let F : (Σ _ : Bool, truncatedTetrahedron twoIdeal) → shell Φ :=
    fun p => ⟨Φ ⟨p.2.1, hmem p⟩ p.1, ⟨p.2.1, hmem p⟩, p.1, p.2.2.2 1 (Or.inr rfl), rfl⟩
  have hFc : Continuous F := by
    refine Continuous.subtype_mk ?_ _
    refine continuous_sigma fun b => ?_
    exact (hc b).comp (continuous_subtype_val.subtype_mk _)
  have hF : ∀ p q, GlueStep (Equiv.prodComm (Fin 4) Bool) (fun _ => 1)
      (fun _ : Bool => twoIdeal) p q → F p = F q := by
    rintro ⟨b, x, hx⟩ ⟨b', y, hy⟩ ⟨a, hb, h0, hb', hxy⟩
    refine Subtype.ext ((hi _ _ _ _).2 ⟨Subtype.ext ?_, Or.inr ⟨a, h0⟩⟩)
    exact hxy.symm
  have hinj : Function.Injective (Quot.lift F hF) := by
    rintro ⟨b, x, hx⟩ ⟨b', y, hy⟩ h
    obtain ⟨hxy, hb⟩ := (hi _ _ _ _).1 (congrArg Subtype.val h)
    have hxy' : x = y := congrArg Subtype.val hxy
    subst hxy'
    rcases hb with rfl | ⟨a, ha⟩
    · rfl
    · cases b <;> cases b'
      · rfl
      · exact Quot.sound ⟨a, rfl, ha, rfl, rfl⟩
      · exact (Quot.sound ⟨a, rfl, ha, rfl, rfl⟩).symm
      · rfl
  have hsurj : Function.Surjective (Quot.lift F hF) := by
    rintro ⟨v, x, b, h1, rfl⟩
    refine ⟨Quot.mk _ ⟨b, ⟨x.1, x.2.1, ?_⟩⟩, rfl⟩
    rintro a (rfl | rfl)
    · exact x.2.2
    · exact h1
  exact ⟨Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective _ ⟨hinj, hsurj⟩)
    (continuous_quot_lift hF hFc)⟩

include hc hi in
/-- The image of the simplex with both corners cut off is connected: the images of the two
copies are connected and meet. -/
theorem isConnected_shell : IsConnected (shell Φ) := by
  have hconv : Convex ℝ (truncatedTetrahedron twoIdeal) := by
    have : truncatedTetrahedron twoIdeal =
        stdSimplex ℝ (Fin 4) ∩ ⋂ a, ⋂ (_ : twoIdeal a), {x | x a ≤ 2 / 3} := by
      ext x
      simp [truncatedTetrahedron]
    rw [this]
    exact (convex_stdSimplex ℝ (Fin 4)).inter
      (convex_iInter fun a => convex_iInter fun _ =>
        convex_halfSpace_le (LinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) a).isLinear _)
  have hx₀ : (![1 / 3, 1 / 3, 1 / 3, 0] : Fin 4 → ℝ) ∈ truncatedTetrahedron twoIdeal := by
    refine ⟨⟨fun a => ?_, ?_⟩, ?_⟩
    · fin_cases a <;> norm_num
    · rw [Fin.sum_univ_four]
      simp only [Matrix.cons_val]
      norm_num
    · rintro a (rfl | rfl) <;> norm_num
  have := isConnected_iff_connectedSpace.1 (hconv.isConnected ⟨_, hx₀⟩)
  have hmem : ∀ x : truncatedTetrahedron twoIdeal, x.1 ∈ truncatedSimplex :=
    fun x => ⟨x.2.1, x.2.2 0 (Or.inl rfl)⟩
  let ψ : Bool → truncatedTetrahedron twoIdeal → EuclideanSpace ℝ (Fin 3) :=
    fun b x => Φ ⟨x.1, hmem x⟩ b
  have hψ : ∀ b, Continuous (ψ b) := fun b =>
    (hc b).comp (continuous_subtype_val.subtype_mk _)
  have hshell : shell Φ = range (ψ false) ∪ range (ψ true) := by
    ext v
    constructor
    · rintro ⟨x, b, h1, rfl⟩
      have hx : x.1 ∈ truncatedTetrahedron twoIdeal := by
        refine ⟨x.2.1, ?_⟩
        rintro a (rfl | rfl)
        · exact x.2.2
        · exact h1
      cases b
      · exact Or.inl ⟨⟨x.1, hx⟩, rfl⟩
      · exact Or.inr ⟨⟨x.1, hx⟩, rfl⟩
    · rintro (⟨x, rfl⟩ | ⟨x, rfl⟩)
      · exact ⟨⟨x.1, hmem x⟩, false, x.2.2 1 (Or.inr rfl), rfl⟩
      · exact ⟨⟨x.1, hmem x⟩, true, x.2.2 1 (Or.inr rfl), rfl⟩
  rw [hshell]
  refine IsConnected.union ?_ (isConnected_range (hψ false)) (isConnected_range (hψ true))
  exact ⟨ψ false ⟨_, hx₀⟩, ⟨⟨_, hx₀⟩, rfl⟩, ⟨⟨_, hx₀⟩, (hi _ _ _ _).2 ⟨rfl, Or.inr ⟨3, rfl⟩⟩⟩⟩

end Ball

/-! ### The homotopy type and the homology of the space -/

/-- The space of the doubled tetrahedron with the corners at two vertices cut off, the 3-sphere
minus two open balls, is homotopy equivalent to the 2-sphere. -/
theorem nonempty_homotopyEquiv_sphere :
    Nonempty (ContinuousMap.HomotopyEquiv Space (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)) := by
  obtain ⟨Φ, hc, hr, hi, hs⟩ := exists_map_truncated_double
  obtain ⟨e⟩ := nonempty_homeomorph_shell hc hi
  obtain ⟨h⟩ := nonempty_homotopyEquiv_shell hc hr hi hs
  exact ⟨e.toHomotopyEquiv.trans h⟩

/-- The space of the doubled tetrahedron with the corners at two vertices cut off is
connected. -/
instance connectedSpace : ConnectedSpace Space := by
  obtain ⟨Φ, hc, hr, hi, hs⟩ := exists_map_truncated_double
  obtain ⟨e⟩ := nonempty_homeomorph_shell hc hi
  have := isConnected_iff_connectedSpace.1 (isConnected_shell hc hi)
  exact e.symm.surjective.connectedSpace e.symm.continuous

/-- The second homology with coefficients `ℤ/2` of a space that has the homotopy type of the
2-sphere has dimension `1`. -/
theorem finrank_singularHomology_two_of_homotopyEquiv_sphere {M : Type} [TopologicalSpace M]
    (h : ContinuousMap.HomotopyEquiv M (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)) :
    Module.finrank (ZMod 2) (((AlgebraicTopology.singularHomologyFunctor
      (ModuleCat.{0} (ZMod 2)) 2).obj (ModuleCat.of (ZMod 2) (ZMod 2))).obj
        (TopCat.of M)) = 1 := by
  obtain ⟨e⟩ := AlgebraicTopology.nonempty_singularHomology_sphere_linearEquiv
    (ModuleCat.of (ZMod 2) (ZMod 2)) (d := 2) (by norm_num)
  rw [((AlgebraicTopology.singularHomologyLinearEquivOfHomotopyEquiv
    (ModuleCat.of (ZMod 2) (ZMod 2)) 2 h).trans e).finrank_eq]
  exact Module.finrank_self (ZMod 2)

/-- The first homology with coefficients `ℤ/2` of a space that has the homotopy type of the
2-sphere vanishes. -/
theorem finrank_singularHomology_one_of_homotopyEquiv_sphere {M : Type} [TopologicalSpace M]
    (h : ContinuousMap.HomotopyEquiv M (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)) :
    Module.finrank (ZMod 2) (((AlgebraicTopology.singularHomologyFunctor
      (ModuleCat.{0} (ZMod 2)) 1).obj (ModuleCat.of (ZMod 2) (ZMod 2))).obj
        (TopCat.of M)) = 0 := by
  have := AlgebraicTopology.subsingleton_singularHomology_sphere
    (M := ModuleCat.of (ZMod 2) (ZMod 2)) (k := 1) (d := 2) (by norm_num) (by norm_num)
  rw [(AlgebraicTopology.singularHomologyLinearEquivOfHomotopyEquiv
    (ModuleCat.of (ZMod 2) (ZMod 2)) 1 h).finrank_eq]
  exact Module.finrank_zero_of_subsingleton

/-- The second homology with coefficients `ℤ/2` of the space of the doubled tetrahedron with
the corners at two vertices cut off has dimension `1`. -/
theorem finrank_singularHomology_two :
    Module.finrank (ZMod 2) (((AlgebraicTopology.singularHomologyFunctor
      (ModuleCat.{0} (ZMod 2)) 2).obj (ModuleCat.of (ZMod 2) (ZMod 2))).obj
        (TopCat.of Space)) = 1 := by
  obtain ⟨h⟩ := nonempty_homotopyEquiv_sphere
  exact finrank_singularHomology_two_of_homotopyEquiv_sphere h

/-- The first homology with coefficients `ℤ/2` of the space of the doubled tetrahedron with
the corners at two vertices cut off vanishes. -/
theorem finrank_singularHomology_one :
    Module.finrank (ZMod 2) (((AlgebraicTopology.singularHomologyFunctor
      (ModuleCat.{0} (ZMod 2)) 1).obj (ModuleCat.of (ZMod 2) (ZMod 2))).obj
        (TopCat.of Space)) = 0 := by
  obtain ⟨h⟩ := nonempty_homotopyEquiv_sphere
  exact finrank_singularHomology_one_of_homotopyEquiv_sphere h

end ThickenedSphere

end TuraevViro
