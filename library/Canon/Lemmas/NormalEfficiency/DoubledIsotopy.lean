/-
Two isotopies of the 3-sphere glued from two tetrahedra.
-/
import Canon.Lemmas.Checks.NormalSurface.Manifold
import Canon.Lemmas.NormalEfficiency.TetrahedronPart
import Canon.Lemmas.NormalEfficiency.TruncatedInclusion
import Canon.Published3.Triangulation.OneAndTwoTetrahedra
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Topology.CompactOpen
import Mathlib.Topology.UnitInterval

/-!
# Isotopies of the double of a tetrahedron

A motion of the tetrahedron that keeps the boundary in place, but need not fix it, is a motion of
both halves of the double of the tetrahedron.  There are two examples.  The tetrahedron can be
stretched towards a vertex; this preserves all its faces.  It can also be turned about the axis
through the midpoints of two opposite edges, if it is deformed so that the boundary stays in place.
This does not preserve the faces: half a turn exchanges the vertices in pairs.

## Main results

* `ComparisonTheorems.NormalEfficiency.exists_isotopy_double`: motions that keep the boundary in place
  give isotopies of the double.
* `ComparisonTheorems.NormalEfficiency.exists_stretch`: the stretch.
* `ComparisonTheorems.NormalEfficiency.exists_turn`: the turn.
-/

noncomputable section

open Set Filter Topology TuraevViro Published3

namespace ComparisonTheorems.NormalEfficiency

/-- The point of the double with the coordinates `x` in the tetrahedron `t`. -/
def doublePoint (t : Bool) (x : stdSimplex ℝ (Fin 4)) : DoubledSpace fun _ => False :=
  Quot.mk _ ⟨t, x.1, x.2, fun _ h => h.elim⟩

/-- Every point of the double lies in one of its halves. -/
theorem exists_doublePoint (p : DoubledSpace fun _ => False) : ∃ t x, doublePoint t x = p := by
  obtain ⟨⟨t, x⟩, rfl⟩ := Quot.exists_rep p
  exact ⟨t, ⟨x.1, x.2.1⟩, rfl⟩

/-- Points of the boundary are the same in both halves. -/
theorem doublePoint_eq_of_zero {x : stdSimplex ℝ (Fin 4)} {a : Fin 4} (ha : x.1 a = 0)
    (t t' : Bool) : doublePoint t x = doublePoint t' x := by
  have h : doublePoint false x = doublePoint true x := Quot.sound ⟨a, rfl, ha, rfl, rfl⟩
  cases t <;> cases t' <;> first | rfl | exact h | exact h.symm

/-- The coordinates of a point of the double, in either half. -/
def doubleCoord : DoubledSpace (fun _ => False) → stdSimplex ℝ (Fin 4) :=
  Quot.lift (fun p => ⟨p.2.1, p.2.2.1⟩) fun _ _ ⟨_, _, _, _, h⟩ => Subtype.ext h.symm

/-- The subset of the double that has the part `Z` in both halves. -/
def doubleSet (Z : Set (stdSimplex ℝ (Fin 4))) : Set (DoubledSpace fun _ => False) :=
  doubleCoord ⁻¹' Z

/-- Both parts of a doubled subset are that subset. -/
theorem tetrahedronPart_doubleSet (Z : Set (stdSimplex ℝ (Fin 4)))
    (t : (doubledTetrahedron fun _ => False).Tet) :
    tetrahedronPart (doubledTetrahedron fun _ => False) t (doubleSet Z) = Z :=
  Set.ext fun x => ⟨fun ⟨_, h⟩ => h, fun h => ⟨⟨x.2, fun _ h => h.elim⟩, h⟩⟩

/-- Normal discs in one half, doubled, form a closed surface. -/
theorem isClosedManifold_doubleSet {Z : Set (stdSimplex ℝ (Fin 4))}
    (hZ : _root_.NormalSurface.IsNormalPieces Z) :
    TopManifold.IsClosedManifold 2 (doubleSet Z) := by
  obtain ⟨g, hg⟩ := (doubledTetrahedron fun _ => False).exists_tetrahedralGluing
  refine (TetrahedralGluing.Checks.isClosedManifold_of_isNormalSurface (g := g)
    (S := inclusion hg '' doubleSet Z) fun t => ?_).of_homeomorph
    ((isClosedEmbedding_inclusion hg).isEmbedding.homeomorphImage _).symm
  rw [tetrahedronPart_image_inclusion]
  exact (congrArg _root_.NormalSurface.IsNormalPieces (tetrahedronPart_doubleSet Z t)).mpr hZ

/-- The points halfway between two opposite edges form a flat quadrilateral. -/
theorem isDiscSeparating_halfway (j : Fin 3) :
    _root_.NormalSurface.IsDiscSeparating {0, j.succ}
      {x | (x : Fin 4 → ℝ) 0 + (x : Fin 4 → ℝ) j.succ = 1 / 2} := by
  refine ⟨.refl _, fun i => if i ∈ ({0, j.succ} : Finset (Fin 4)) then -1 else 1,
    fun _ _ => Iff.rfl, fun i hi => ?_, fun i hi => ?_, ?_⟩
  · simp only [if_pos hi]
    norm_num
  · simp only [if_neg hi]
    norm_num
  refine (Set.ext fun x => ?_ : _ = {x | _root_.NormalSurface.affineValue _ x = 0}).trans
    (image_id _).symm
  have h : ∑ i, (x : Fin 4 → ℝ) i = 1 := x.2.2
  rw [Fin.sum_univ_four] at h
  rw [mem_ofPred_eq, mem_ofPred_eq, _root_.NormalSurface.affineValue, Fin.sum_univ_four]
  fin_cases j <;> simp <;> constructor <;> intro h1 <;> linarith

/-- The points of the boundary of the tetrahedron. -/
def IsOnBoundary (x : stdSimplex ℝ (Fin 4)) : Prop :=
  ∃ a, x.1 a = 0

/-- A map of the tetrahedron that keeps the boundary in place, applied to both halves of the
double. -/
def doubleMap (h : stdSimplex ℝ (Fin 4) → stdSimplex ℝ (Fin 4))
    (hb : ∀ x, IsOnBoundary x → IsOnBoundary (h x)) :
    DoubledSpace (fun _ => False) → DoubledSpace fun _ => False :=
  Quot.lift (fun p => doublePoint p.1 (h ⟨p.2.1, p.2.2.1⟩)) <| by
    rintro ⟨t, x⟩ ⟨t', x'⟩ ⟨f, -, hx, -, hx'⟩
    obtain rfl : x' = x := Subtype.ext hx'
    obtain ⟨a, ha⟩ := hb ⟨x'.1, x'.2.1⟩ ⟨f, hx⟩
    exact doublePoint_eq_of_zero ha t t'

/-- Each half of the double is a continuous image of the tetrahedron. -/
theorem continuous_doublePoint (t : Bool) : Continuous (doublePoint t) :=
  continuous_quot_mk.comp (continuous_sigmaMk.comp (continuous_subtype_val.subtype_mk _))

/-- The double has the quotient topology of two tetrahedra. -/
theorem continuous_of_doublePoint {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [LocallyCompactSpace X] {f : X × DoubledSpace (fun _ => False) → Y}
    (hf : ∀ t, Continuous fun p : X × stdSimplex ℝ (Fin 4) => f (p.1, doublePoint t p.2)) :
    Continuous f := by
  have hq : IsQuotientMap (Quot.mk _ : (Σ _ : Bool, truncatedTetrahedron fun _ => False) →
      DoubledSpace fun _ => False) := isQuotientMap_quot_mk
  refine hq.continuous_lift_prod_right (continuous_iff_continuousAt.2 fun ⟨s, t, x⟩ => ?_)
  have hs := IsOpenEmbedding.sigmaMk (σ := fun _ : Bool => truncatedTetrahedron fun _ => False)
    (i := t)
  refine (IsOpenEmbedding.id.prodMap hs).continuousAt_iff (x := (s, x)) |>.1 ?_
  have h1 : Continuous fun p : X × (truncatedTetrahedron fun _ => False) =>
      ((p.1, ⟨p.2.1, p.2.2.1⟩) : X × stdSimplex ℝ (Fin 4)) :=
    continuous_fst.prodMk ((continuous_subtype_val.comp continuous_snd).subtype_mk _)
  exact ((hf t).comp h1).continuousAt

/-- **Motions of the tetrahedron that keep the boundary in place** are isotopies of the double. -/
theorem exists_isotopy_double (h : unitInterval → stdSimplex ℝ (Fin 4) ≃ₜ stdSimplex ℝ (Fin 4))
    (hc : Continuous fun p : unitInterval × stdSimplex ℝ (Fin 4) => h p.1 p.2)
    (hb : ∀ s x, IsOnBoundary (h s x) ↔ IsOnBoundary x) :
    ∃ H : unitInterval → DoubledSpace (fun _ => False) ≃ₜ DoubledSpace fun _ => False,
      Continuous (fun p : unitInterval × DoubledSpace (fun _ => False) => H p.1 p.2) ∧
        ∀ s t x, H s (doublePoint t x) = doublePoint t (h s x) := by
  have hb' : ∀ s x, IsOnBoundary x → IsOnBoundary ((h s).symm x) := fun s x hx =>
    (hb s _).1 (by rwa [Homeomorph.apply_symm_apply])
  have hcont (k : stdSimplex ℝ (Fin 4) → stdSimplex ℝ (Fin 4)) (hk : Continuous k)
      (hkb : ∀ x, IsOnBoundary x → IsOnBoundary (k x)) : Continuous (doubleMap k hkb) :=
    (continuous_of_doublePoint (X := Unit) (f := fun p => doubleMap k hkb p.2) fun t =>
      (continuous_doublePoint t).comp (hk.comp continuous_snd)).comp (.prodMk_right ())
  refine ⟨fun s =>
    { toFun := doubleMap (h s) fun x => (hb s x).2
      invFun := doubleMap (h s).symm (hb' s)
      left_inv := fun p => ?_
      right_inv := fun p => ?_
      continuous_toFun := hcont _ (h s).continuous _
      continuous_invFun := hcont _ (h s).symm.continuous _ }, ?_, fun _ _ _ => rfl⟩
  · obtain ⟨t, x, rfl⟩ := exists_doublePoint p
    exact congrArg (doublePoint t) ((h s).symm_apply_apply x)
  · obtain ⟨t, x, rfl⟩ := exists_doublePoint p
    exact congrArg (doublePoint t) ((h s).apply_symm_apply x)
  · exact continuous_of_doublePoint fun t => (continuous_doublePoint t).comp hc

section Stretch

/-- The coordinate at the vertex `0` multiplied by `c`, and all divided by the sum. -/
def stretch (c : ℝ) (x : Fin 4 → ℝ) : Fin 4 → ℝ :=
  fun i => ![c * x 0, x 1, x 2, x 3] i / (1 + (c - 1) * x 0)

variable {c : ℝ} (hc : 0 < c) {x : Fin 4 → ℝ} (hx : x ∈ stdSimplex ℝ (Fin 4))

include hc hx

/-- The sum by which a stretch divides is positive. -/
theorem stretch_pos : 0 < 1 + (c - 1) * x 0 := by
  have h1 : x 0 ≤ 1 := hx.2 ▸ Finset.single_le_sum (fun i _ => hx.1 i) (Finset.mem_univ 0)
  rcases (hx.1 0).eq_or_lt with h | h
  · simp [← h]
  · nlinarith [mul_pos hc h]

/-- A stretch maps the tetrahedron to itself. -/
theorem stretch_mem : stretch c x ∈ stdSimplex ℝ (Fin 4) := by
  have h := stretch_pos hc hx
  refine ⟨fun i => div_nonneg ?_ h.le, ?_⟩
  · have h0 := mul_nonneg hc.le (hx.1 0)
    have h1 := hx.1 1
    have h2 := hx.1 2
    have h3 := hx.1 3
    fin_cases i <;> assumption
  · have hs := hx.2
    rw [Fin.sum_univ_four] at hs ⊢
    simp only [stretch, ← add_div]
    rw [div_eq_one_iff_eq h.ne']
    simp
    linarith

/-- A stretch preserves every face. -/
theorem stretch_eq_zero_iff (i : Fin 4) : stretch c x i = 0 ↔ x i = 0 := by
  have h := (stretch_pos hc hx).ne'
  rw [stretch, div_eq_zero_iff, or_iff_left h]
  fin_cases i <;> simp [hc.ne']

/-- The stretch by the inverse factor is the inverse map. -/
theorem stretch_stretch : stretch c⁻¹ (stretch c x) = x := by
  have h := stretch_pos hc hx
  have hc' := inv_mul_cancel₀ hc.ne'
  have h1 : 1 + (c⁻¹ - 1) * (c * x 0 / (1 + (c - 1) * x 0)) = 1 / (1 + (c - 1) * x 0) := by
    rw [eq_div_iff h.ne', add_mul, mul_assoc, div_mul_cancel₀ _ h.ne']
    linear_combination x 0 * hc'
  have h2 : ∀ u, u / (1 + (c - 1) * x 0) / (1 / (1 + (c - 1) * x 0)) = u := fun u => by
    rw [div_div_div_cancel_right₀ h.ne', div_one]
  funext i
  have h0 : (stretch c x) 0 = c * x 0 / (1 + (c - 1) * x 0) := rfl
  rw [stretch, h0, h1]
  fin_cases i
  · change c⁻¹ * (c * x 0 / (1 + (c - 1) * x 0)) / _ = x 0
    rw [← mul_div_assoc, ← mul_assoc, hc', one_mul, h2]
  all_goals exact h2 _

end Stretch

/-- **A stretch of the tetrahedron** that preserves its faces carries any level between the vertex
`0` and the opposite side to any other. -/
theorem exists_stretch {r r' : ℝ} (hr : r ∈ Ioo 0 1) (hr' : r' ∈ Ioo 0 1) :
    ∃ h : unitInterval → stdSimplex ℝ (Fin 4) ≃ₜ stdSimplex ℝ (Fin 4),
      Continuous (fun p : unitInterval × stdSimplex ℝ (Fin 4) => h p.1 p.2) ∧ (∀ x, h 0 x = x) ∧
        (∀ s x i, (h s x).1 i = 0 ↔ x.1 i = 0) ∧ ∀ x, (h 1 x).1 0 = r' ↔ x.1 0 = r := by
  have h1 : 0 < 1 - r := sub_pos.2 hr.2
  have h2 : 0 < 1 - r' := sub_pos.2 hr'.2
  let k : ℝ := r' * (1 - r) / (r * (1 - r'))
  have hk : 0 < k := div_pos (mul_pos hr'.1 h1) (mul_pos hr.1 h2)
  let c (s : unitInterval) : ℝ := 1 + s * (k - 1)
  have hc : ∀ s, 0 < c s := fun s => by
    have h0 := s.2.1
    have h3 := s.2.2
    rcases h0.eq_or_lt with h | h
    · simp [c, ← h]
    · simp only [c]
      nlinarith [mul_pos h hk]
  have hcc : Continuous c := by fun_prop
  have hcont {c : unitInterval → ℝ} (h0 : ∀ s, 0 < c s) (hcc : Continuous c) :
      Continuous fun p : unitInterval × stdSimplex ℝ (Fin 4) =>
        (⟨stretch (c p.1) p.2.1, stretch_mem (h0 p.1) p.2.2⟩ : stdSimplex ℝ (Fin 4)) := by
    have hx (i : Fin 4) : Continuous fun p : unitInterval × stdSimplex ℝ (Fin 4) => p.2.1 i :=
      (continuous_apply i).comp (continuous_subtype_val.comp continuous_snd)
    refine (continuous_pi fun i => Continuous.div ?_ ?_
      fun p : unitInterval × stdSimplex ℝ (Fin 4) => (stretch_pos (h0 p.1) p.2.2).ne').subtype_mk _
    · have h4 := hx 0
      have h5 := hx i
      fin_cases i
      · exact (hcc.comp continuous_fst).mul h4
      all_goals exact h5
    · exact continuous_const.add (((hcc.comp continuous_fst).sub continuous_const).mul (hx 0))
  refine ⟨fun s =>
    { toFun := fun x => ⟨stretch (c s) x.1, stretch_mem (hc s) x.2⟩
      invFun := fun x => ⟨stretch (c s)⁻¹ x.1, stretch_mem (inv_pos.2 (hc s)) x.2⟩
      left_inv := fun x => Subtype.ext (stretch_stretch (hc s) x.2)
      right_inv := fun x => Subtype.ext (by
        have := stretch_stretch (inv_pos.2 (hc s)) x.2
        rwa [inv_inv] at this)
      continuous_toFun := (hcont hc hcc).comp (.prodMk_right s)
      continuous_invFun := (hcont (fun s => inv_pos.2 (hc s))
        (hcc.inv₀ fun s => (hc s).ne')).comp (.prodMk_right s) }, hcont hc hcc, fun x => ?_,
    fun s x i => stretch_eq_zero_iff (hc s) x.2 i, fun x => ?_⟩
  · refine Subtype.ext (funext fun i => ?_)
    change stretch (c 0) x.1 i = x.1 i
    simp only [stretch, c]
    fin_cases i <;> simp
  · change stretch (c 1) x.1 0 = r' ↔ _
    have e : c 1 = k := by simp [c]
    have h4 := stretch_pos hk x.2
    rw [e, stretch, div_eq_iff h4.ne']
    have hkr : k * (r * (1 - r')) = r' * (1 - r) := div_mul_cancel₀ _ (mul_pos hr.1 h2).ne'
    change k * x.1 0 = r' * _ ↔ _
    refine ⟨fun h => mul_left_cancel₀ hr'.1.ne' ?_, fun h => ?_⟩
    · linear_combination r * h - x.1 0 * hkr
    · rw [h]
      linear_combination hkr

section Turn

/-- The least of the barycentric coordinates. -/
def leastCoord (x : Fin 4 → ℝ) : ℝ :=
  min (min (x 0) (x 1)) (min (x 2) (x 3))

/-- The turn by the angle `θ` about the axis through the midpoints of the edges `{0, 1}` and
`{2, 3}`, a linear map. -/
def turn (θ : ℝ) (x : Fin 4 → ℝ) : Fin 4 → ℝ :=
  ![(x 0 + x 1 + ((x 0 - x 1) * Real.cos θ - (x 2 - x 3) * Real.sin θ)) / 2,
    (x 0 + x 1 - ((x 0 - x 1) * Real.cos θ - (x 2 - x 3) * Real.sin θ)) / 2,
    (x 2 + x 3 + ((x 0 - x 1) * Real.sin θ + (x 2 - x 3) * Real.cos θ)) / 2,
    (x 2 + x 3 - ((x 0 - x 1) * Real.sin θ + (x 2 - x 3) * Real.cos θ)) / 2]

/-- The point `x` moved along the ray from the centre of the tetrahedron, by the factor `r`. -/
def scale (r : ℝ) (x : Fin 4 → ℝ) : Fin 4 → ℝ :=
  fun i => 1 / 4 + r * (x i - 1 / 4)

/-- The turn, stretched so that the least coordinate of every point is kept. -/
def turned (θ : ℝ) (x : Fin 4 → ℝ) : Fin 4 → ℝ :=
  scale ((1 / 4 - leastCoord x) / (1 / 4 - leastCoord (turn θ x))) (turn θ x)

/-- A turn keeps the sum of the coordinates. -/
theorem sum_turn (θ : ℝ) (x : Fin 4 → ℝ) : ∑ i, turn θ x i = ∑ i, x i := by
  simp only [turn, Fin.sum_univ_four]
  simp
  ring

/-- The turn by the opposite angle is the inverse map. -/
theorem turn_neg_turn (θ : ℝ) (x : Fin 4 → ℝ) : turn (-θ) (turn θ x) = x := by
  have h := Real.sin_sq_add_cos_sq θ
  funext i
  fin_cases i <;> simp [turn]
  · linear_combination (x 0 - x 1) / 2 * h
  · linear_combination -(x 0 - x 1) / 2 * h
  · linear_combination (x 2 - x 3) / 2 * h
  · linear_combination -(x 2 - x 3) / 2 * h

/-- Turns commute with motions along the rays from the centre. -/
theorem turn_scale (θ r : ℝ) (x : Fin 4 → ℝ) : turn θ (scale r x) = scale r (turn θ x) := by
  funext i
  fin_cases i <;> simp [turn, scale] <;> ring

/-- No coordinate is smaller than the least one. -/
theorem leastCoord_le (x : Fin 4 → ℝ) (i : Fin 4) : leastCoord x ≤ x i := by
  unfold leastCoord
  fin_cases i <;> simp

/-- Some coordinate is the least one. -/
theorem exists_eq_leastCoord (x : Fin 4 → ℝ) : ∃ i, x i = leastCoord x := by
  unfold leastCoord
  rcases min_choice (min (x 0) (x 1)) (min (x 2) (x 3)) with h | h <;> rw [h]
  · rcases min_choice (x 0) (x 1) with h | h <;> rw [h] <;> exact ⟨_, rfl⟩
  · rcases min_choice (x 2) (x 3) with h | h <;> rw [h] <;> exact ⟨_, rfl⟩

/-- The least coordinate after a motion along the rays from the centre. -/
theorem leastCoord_scale {r : ℝ} (hr : 0 ≤ r) (x : Fin 4 → ℝ) :
    leastCoord (scale r x) = 1 / 4 + r * (leastCoord x - 1 / 4) := by
  obtain ⟨i, hi⟩ := exists_eq_leastCoord x
  obtain ⟨j, hj⟩ := exists_eq_leastCoord (scale r x)
  refine le_antisymm (hi ▸ leastCoord_le (scale r x) i) ?_
  rw [← hj]
  exact add_le_add_right (mul_le_mul_of_nonneg_left (sub_le_sub_right (leastCoord_le x j) _) hr) _

/-- Two motions along the rays from the centre compose to one. -/
theorem scale_scale (r s : ℝ) (x : Fin 4 → ℝ) : scale r (scale s x) = scale (r * s) x := by
  funext i
  simp only [scale]
  ring

/-- The factor one moves no point. -/
theorem scale_one (x : Fin 4 → ℝ) : scale 1 x = x := by
  funext i
  simp only [scale]
  ring

/-- The least coordinate is at most `1 / 4`, with equality in the centre alone. -/
theorem eq_of_leastCoord {x : Fin 4 → ℝ} (hx : ∑ i, x i = 1) (h : 1 / 4 ≤ leastCoord x) :
    x = fun _ => 1 / 4 := by
  have h0 := fun i => h.trans (leastCoord_le x i)
  rw [Fin.sum_univ_four] at hx
  funext i
  have h1 := h0 0
  have h2 := h0 1
  have h3 := h0 2
  have h4 := h0 3
  fin_cases i <;> simp <;> linarith

section Turned

variable {θ : ℝ} {x : Fin 4 → ℝ} (hx : ∑ i, x i = 1)

include hx

/-- The least coordinate is at most that of the centre. -/
theorem leastCoord_le_centre : leastCoord x ≤ 1 / 4 := by
  rw [Fin.sum_univ_four] at hx
  have h := leastCoord_le x
  linarith [h 0, h 1, h 2, h 3]

/-- The turn moves only the centre to the centre. -/
theorem leastCoord_turn_lt (h : leastCoord x < 1 / 4) : leastCoord (turn θ x) < 1 / 4 := by
  by_contra! h1
  have e := eq_of_leastCoord ((sum_turn θ x).trans hx) h1
  have e' := turn_neg_turn θ x
  rw [e] at e'
  have : turn (-θ) (fun _ => 1 / 4) = fun _ => 1 / 4 := by
    funext i
    fin_cases i <;> simp [turn]
  rw [← e', this] at h
  simp [leastCoord] at h

/-- The stretched turn fixes the centre. -/
theorem turned_of_centre (h : ¬leastCoord x < 1 / 4) : turned θ x = x := by
  obtain rfl := eq_of_leastCoord hx (not_lt.1 h)
  funext i
  simp [turned, scale, leastCoord]

/-- The stretched turn keeps the least coordinate. -/
theorem leastCoord_turned : leastCoord (turned θ x) = leastCoord x := by
  by_cases h : leastCoord x < 1 / 4
  · have h1 := leastCoord_turn_lt hx (θ := θ) h
    rw [turned, leastCoord_scale (div_nonneg (by linarith) (by linarith))]
    rw [← neg_sub (1 / 4) (leastCoord (turn θ x)), mul_neg, div_mul_cancel₀ _ (by linarith)]
    ring
  · rw [turned_of_centre hx h]

/-- The stretched turn keeps the sum of the coordinates. -/
theorem sum_turned : ∑ i, turned θ x i = 1 := by
  have h := (sum_turn θ x).trans hx
  rw [Fin.sum_univ_four] at h ⊢
  simp only [turned, scale]
  linear_combination (1 / 4 - leastCoord x) / (1 / 4 - leastCoord (turn θ x)) * h

/-- The stretched turn by the opposite angle is the inverse map. -/
theorem turned_neg_turned : turned (-θ) (turned θ x) = x := by
  by_cases h : leastCoord x < 1 / 4
  · have h1 := leastCoord_turn_lt hx (θ := θ) h
    have h2 : 0 < 1 / 4 - leastCoord x := by linarith
    have h3 : 0 < 1 / 4 - leastCoord (turn θ x) := by linarith
    rw [turned, leastCoord_turned hx]
    set r := (1 / 4 - leastCoord x) / (1 / 4 - leastCoord (turn θ x)) with hr
    have hr0 : 0 < r := div_pos h2 h3
    have e : turn (-θ) (turned θ x) = scale r x := by
      rw [turned, turn_scale, turn_neg_turn]
    rw [e, leastCoord_scale hr0.le, scale_scale]
    convert scale_one x using 2
    rw [show 1 / 4 - (1 / 4 + r * (leastCoord x - 1 / 4)) = (1 / 4 - leastCoord x) * r by ring,
      div_mul_eq_mul_div, div_self (mul_pos h2 hr0).ne']
  · rw [turned_of_centre hx h, turned_of_centre hx h]

end Turned

/-- The least coordinate is a continuous function. -/
theorem continuous_leastCoord : Continuous leastCoord := by
  unfold leastCoord
  fun_prop

/-- A turn depends continuously on the angle and on the point. -/
theorem continuous_turn : Continuous fun p : ℝ × (Fin 4 → ℝ) => turn p.1 p.2 := by
  refine continuous_pi fun i => ?_
  fin_cases i <;> simp [turn] <;> fun_prop

/-- The stretched turn depends continuously on the angle and on the point. -/
theorem continuous_turned :
    Continuous fun p : ℝ × stdSimplex ℝ (Fin 4) => turned p.1 p.2.1 := by
  refine continuous_iff_continuousAt.2 fun ⟨θ, x⟩ => ?_
  have hl : Continuous fun p : ℝ × stdSimplex ℝ (Fin 4) => leastCoord p.2.1 :=
    continuous_leastCoord.comp (continuous_subtype_val.comp continuous_snd)
  by_cases h : leastCoord x.1 < 1 / 4
  · have ht : Continuous fun p : ℝ × stdSimplex ℝ (Fin 4) => turn p.1 p.2.1 :=
      continuous_turn.comp (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))
    have h1 := leastCoord_turn_lt x.2.2 (θ := θ) h
    refine continuousAt_pi.2 fun i => ?_
    refine continuousAt_const.add (ContinuousAt.mul (ContinuousAt.div ?_ ?_ (by linarith)) ?_)
    · exact (continuous_const.sub hl).continuousAt
    · exact (continuous_const.sub (continuous_leastCoord.comp ht)).continuousAt
    · exact (((continuous_apply i).comp ht).sub continuous_const).continuousAt
  · have e := eq_of_leastCoord x.2.2 (not_lt.1 h)
    refine continuousAt_pi.2 fun i => ?_
    have e1 : leastCoord x.1 = 1 / 4 := le_antisymm (leastCoord_le_centre x.2.2) (not_lt.1 h)
    rw [ContinuousAt]
    dsimp only
    rw [turned_of_centre x.2.2 h, e]
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le
      (g := fun p : ℝ × stdSimplex ℝ (Fin 4) => leastCoord p.2.1)
      (h := fun p : ℝ × stdSimplex ℝ (Fin 4) => 1 - 3 * leastCoord p.2.1) ?_ ?_ ?_ ?_
    · simpa only [e1] using hl.tendsto (θ, x)
    · have h2 : Continuous fun p : ℝ × stdSimplex ℝ (Fin 4) => 1 - 3 * leastCoord p.2.1 :=
        continuous_const.sub (continuous_const.mul hl)
      simpa only [e1, show (1 : ℝ) - 3 * (1 / 4) = 1 / 4 by norm_num] using h2.tendsto (θ, x)
    · intro p
      exact (leastCoord_turned p.2.2.2).symm.le.trans (leastCoord_le _ i)
    · intro p
      have h1 := sum_turned (θ := p.1) p.2.2.2
      have h2 := leastCoord_le (turned p.1 p.2.1)
      rw [leastCoord_turned p.2.2.2] at h2
      rw [Fin.sum_univ_four] at h1
      have h3 := h2 0
      have h4 := h2 1
      have h5 := h2 2
      have h6 := h2 3
      fin_cases i <;> dsimp <;> linarith

/-- The stretched turn maps the tetrahedron to itself. -/
theorem turned_mem (θ : ℝ) {x : Fin 4 → ℝ} (hx : x ∈ stdSimplex ℝ (Fin 4)) :
    turned θ x ∈ stdSimplex ℝ (Fin 4) := by
  obtain ⟨i, hi⟩ := exists_eq_leastCoord x
  refine ⟨fun j => (hx.1 i).trans ?_, sum_turned hx.2⟩
  rw [hi, ← leastCoord_turned hx.2 (θ := θ)]
  exact leastCoord_le _ j

/-- The turn by the angle zero moves no point. -/
theorem turned_zero {x : Fin 4 → ℝ} (hx : ∑ i, x i = 1) : turned 0 x = x := by
  have h : turn 0 x = x := by
    funext i
    fin_cases i <;> simp [turn]
  by_cases h1 : leastCoord x < 1 / 4
  · rw [turned, h, div_self (by linarith), scale_one]
  · exact turned_of_centre hx h1

/-- Half a turn exchanges the coordinates in pairs. -/
theorem turned_pi {x : Fin 4 → ℝ} (hx : ∑ i, x i = 1) :
    turned Real.pi x = ![x 1, x 0, x 3, x 2] := by
  have h : turn Real.pi x = ![x 1, x 0, x 3, x 2] := by
    funext i
    fin_cases i <;> simp [turn] <;> ring
  by_cases h1 : leastCoord x < 1 / 4
  · have h2 : leastCoord ![x 1, x 0, x 3, x 2] = leastCoord x := by
      simp [leastCoord, min_comm]
    rw [turned, h, h2, div_self (by linarith), scale_one]
  · rw [turned_of_centre hx h1, eq_of_leastCoord hx (not_lt.1 h1)]
    funext i
    fin_cases i <;> rfl

/-- The boundary is where the least coordinate vanishes. -/
theorem isOnBoundary_iff (x : stdSimplex ℝ (Fin 4)) : IsOnBoundary x ↔ leastCoord x.1 = 0 := by
  obtain ⟨i, hi⟩ := exists_eq_leastCoord x.1
  refine ⟨fun ⟨a, ha⟩ => le_antisymm (ha ▸ leastCoord_le x.1 a) (hi ▸ x.2.1 i), fun h => ⟨i, ?_⟩⟩
  rw [hi, h]

/-- **A turn of the tetrahedron** that keeps the boundary in place, but does not preserve the faces,
exchanges the vertices `0` and `1` and the vertices `2` and `3`. -/
theorem exists_turn :
    ∃ h : unitInterval → stdSimplex ℝ (Fin 4) ≃ₜ stdSimplex ℝ (Fin 4),
      Continuous (fun p : unitInterval × stdSimplex ℝ (Fin 4) => h p.1 p.2) ∧ (∀ x, h 0 x = x) ∧
        (∀ s x, IsOnBoundary (h s x) ↔ IsOnBoundary x) ∧
          ∀ x, (h 1 x).1 = ![x.1 1, x.1 0, x.1 3, x.1 2] := by
  let k (θ : ℝ) (x : stdSimplex ℝ (Fin 4)) : stdSimplex ℝ (Fin 4) :=
    ⟨turned θ x.1, turned_mem θ x.2⟩
  have hk : Continuous fun p : ℝ × stdSimplex ℝ (Fin 4) => k p.1 p.2 :=
    continuous_turned.subtype_mk _
  have hkk : ∀ θ x, k (-θ) (k θ x) = x := fun θ x => Subtype.ext (turned_neg_turned x.2.2)
  have hpi : Continuous fun p : unitInterval × stdSimplex ℝ (Fin 4) =>
    ((p.1 : ℝ) * Real.pi, p.2) := by fun_prop
  refine ⟨fun s =>
    { toFun := k (s * Real.pi)
      invFun := k (-(s * Real.pi))
      left_inv := hkk _
      right_inv := fun x => by
        have := hkk (-(s * Real.pi)) x
        rwa [neg_neg] at this
      continuous_toFun := hk.comp (.prodMk_right _)
      continuous_invFun := hk.comp (.prodMk_right _) }, hk.comp hpi, fun x => ?_, fun s x => ?_,
    fun x => ?_⟩
  · refine Subtype.ext ?_
    change turned ((0 : unitInterval) * Real.pi) x.1 = x.1
    rw [show ((0 : unitInterval) : ℝ) * Real.pi = 0 by simp, turned_zero x.2.2]
  · rw [isOnBoundary_iff, isOnBoundary_iff]
    exact (congrArg (· = 0) (leastCoord_turned x.2.2)).to_iff
  · change turned ((1 : unitInterval) * Real.pi) x.1 = _
    rw [show ((1 : unitInterval) : ℝ) * Real.pi = Real.pi by simp, turned_pi x.2.2]

end Turn

end ComparisonTheorems.NormalEfficiency
