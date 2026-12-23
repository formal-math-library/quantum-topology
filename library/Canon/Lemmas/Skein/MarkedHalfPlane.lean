/-
Arcs of the half-plane with marked points on its boundary: discs bounded by them, and a crossing
of two arcs with its two smoothings.
-/
import Canon.Skein.TangleMonoid
import Canon.Skein.TangleRelations
import Canon.Lemmas.Skein.ArcTangle
import Canon.Lemmas.Skein.GridAnalysis
import Canon.Lemmas.Skein.HalfPlaneBall
import Canon.Lemmas.Skein.HalfPlaneBand
import Canon.Lemmas.Skein.TangleEnds
import Mathlib.Topology.Separation.Lemmas

/-!
# The half-plane with marked points on its boundary

The closed half-plane with the two marked boundary points `(0, 0)` and `(0, 1)` is the simplest
marked surface with a non-trivial arc.  This file provides two tangles with ends over the marked
points, used as examples for the skein algebra of a marked surface: the *U-turn*, an arc joining
the two marked points, and the *teardrop*, an arc leaving and reaching the first marked point.
The teardrop bounds a disc together with the vertical segment between its ends; the U-turn
bounds a disc together with a path over the boundary line, which does not lie over the marked
points.

The second part of the file constructs three explicit stated boundary tangles of the thickened
half-plane, with four ends on the boundary line, which form a skein triple
(`Skein.StatedTangle.IsSkeinTriple`): a crossing of two arcs and its two smoothings.  The
coordinate ball is `(u, v, z) ↦ ((exp (u - v), u + v), z + v - u)`.  It carries the two
coordinate axes of the plane to the graphs `x₀ = exp x₁` and `x₀ = exp (-x₁)`, which cross over
the point `(1, 0)`.  Multiplied by cutoff functions, the two graphs become arcs from the boundary
line to the boundary line; the two smoothings are the ribbons over the graphs
`x₀ = exp (∓ smoothAbs x₁)` and over the curves `w ↦ (exp (-w), ± smoothAbs w)`, cut off in the
same way.  Outside the coordinate ball the three tangles coincide.  Their four ends lie over the
boundary points `(0, -8)`, `(0, r)`, `(0, -10)`, `(0, 9)`, where `r ≥ 9` is a parameter, at the
four different heights `8`, `-r`, `-10`, `9`, so that the end locus may be any set containing the
end points.  For `r > 9` the ends lie over four different boundary points.  For `r = 9` two of
them lie over the boundary point `(0, 9)`, next to the crossing, and one ribbon of the second
smoothing leaves this point and comes back to it: it bounds a disc together with the vertical
segment between its ends.

## Main definitions and statements

* `Skein.MarkedHalfPlane.marks`: the two marked points.
* `Skein.MarkedHalfPlane.uTurn`, `Skein.MarkedHalfPlane.teardrop`: the two tangles.
* `Skein.MarkedHalfPlane.archDisc`: the family of curves sweeping out the disc of an arch.
* `Skein.MarkedHalfPlane.exists_teardrop_disc`: the teardrop is the union of the empty tangle
  and an arc bounding a disc with a vertical segment over a marked point.
* `Skein.MarkedHalfPlane.uTurn_hasSimpleEnds`: the U-turn has one end over each marked point.
* `Skein.HalfPlaneCrossing.ribbon X Y H p q`: the ribbon of half-width `1/4` standing vertically
  over the curve `w ↦ (X w * cut p q w, Y w)`, `p ≤ w ≤ q`, at the heights `H w`, where
  `Skein.HalfPlaneCrossing.cut` is a cutoff function.
* `Skein.HalfPlaneCrossing.isTangleParam_ribbonBand`: ribbons over curves of the half-plane whose
  crossings and end points are separated by the heights form a boundary tangle.
* `Skein.HalfPlaneCrossing.tiltBall`: the coordinate ball.
* `Skein.HalfPlaneCrossing.crossingTangle`, `Skein.HalfPlaneCrossing.zeroTangle`,
  `Skein.HalfPlaneCrossing.inftyTangle`: the crossing and its two smoothings, with
  `Skein.HalfPlaneCrossing.mem_crossingTangle_iff`, `Skein.HalfPlaneCrossing.mem_zeroTangle_iff`,
  `Skein.HalfPlaneCrossing.mem_inftyTangle_iff` (their points near the crossing),
  `Skein.HalfPlaneCrossing.crossingTangle_snd` (their ends) and
  `Skein.HalfPlaneCrossing.crossingTangle_hasSimpleEnds` (for `r > 9`, one end over each boundary
  point).
* `Skein.HalfPlaneCrossing.isSkeinTriple_crossingTangle`: the three tangles form a skein triple.
* `Skein.HalfPlaneCrossing.exists_inftyTangle_disc`: for `r = 9` the second smoothing is the
  union of a tangle and an arc bounding a disc with a vertical segment over a boundary point.
-/

open scoped Manifold ContDiff
open Set

noncomputable section

namespace Skein.MarkedHalfPlane

open HalfPlaneBand

/-- The two marked points `(0, 0)` and `(0, 1)` on the boundary line of the closed half-plane. -/
def marks : Set (EuclideanHalfSpace 2) :=
  {x | x.val 0 = 0 ∧ (x.val 1 = 0 ∨ x.val 1 = 1)}

/-- The point `arch g t` has the coordinates `(t (1 - t), g t)`. -/
theorem arch_eq_pt (g : ℝ → ℝ) (t : ℝ) : arch g t = pt (t * (1 - t)) (g t) := by
  apply EuclideanHalfSpace.ext
  rw [pt_val]
  rfl

/-- An end point of an arch is a marked point when its second coordinate is `0` or `1`. -/
theorem arch_mem_marks {g : ℝ → ℝ} {t : ℝ} (ht : t = 0 ∨ t = 1) (hg : g t = 0 ∨ g t = 1) :
    arch g t ∈ marks := by
  refine ⟨?_, hg⟩
  rw [arch_val_zero]
  rcases ht with rfl | rfl <;> simp

/-- The marked points lie on the boundary of the half-plane. -/
theorem marks_subset_boundary : marks ⊆ (𝓡∂ 2).boundary (EuclideanHalfSpace 2) :=
  fun x hx => (Manifold.mem_boundary_euclideanHalfSpace_iff x).2 hx.1

/-- The two marked points lie in different connected components of the set of marked points. -/
theorem connectedComponentIn_marks_ne :
    connectedComponentIn marks (arch id 0) ≠ connectedComponentIn marks (arch id 1) := by
  intro h
  have m0 : arch id 0 ∈ marks := arch_mem_marks (Or.inl rfl) (Or.inl rfl)
  have m1 : arch id 1 ∈ marks := arch_mem_marks (Or.inr rfl) (Or.inr rfl)
  have h1 : arch id 1 ∈ connectedComponentIn marks (arch id 0) :=
    h ▸ mem_connectedComponentIn m1
  have h0 : arch id 0 ∈ connectedComponentIn marks (arch id 0) :=
    mem_connectedComponentIn m0
  have hf : Continuous fun y : EuclideanHalfSpace 2 => y.val 1 :=
    (EuclideanSpace.proj (1 : Fin 2)).continuous.comp continuous_subtype_val
  have hpre := (isPreconnected_connectedComponentIn (F := marks) (x := arch id 0)).image _
    hf.continuousOn
  have hsub := hpre.Icc_subset (mem_image_of_mem _ h0) (mem_image_of_mem _ h1)
  have hhalf : (1 / 2 : ℝ) ∈ Icc ((arch id 0).val 1) ((arch id 1).val 1) := by
    rw [arch_val_one, arch_val_one]
    constructor <;> norm_num
  obtain ⟨y, hy, hy1⟩ := hsub hhalf
  have hy1' : y.val 1 = 1 / 2 := hy1
  rcases (connectedComponentIn_subset _ _ hy).2 with e | e
  · rw [e] at hy1'
    norm_num at hy1'
  · rw [e] at hy1'
    norm_num at hy1'

/-- The U-turn: the vertical arc over the curve `t ↦ (t (1 - t), t)`, which goes from the marked
point `(0, 0)` at height `h₀` to the marked point `(0, 1)` at height `h₁`, as a tangle with ends
over the marked points. -/
def uTurn (h₀ h₁ : ℝ) (hh : 1 < |h₀ - h₁|) : StatedTangle (𝓡∂ 2) marks Unit :=
  arcTangle ((isTangleParam_uTurn hh).mono marks_subset_boundary (by
    rintro j t (rfl | rfl)
    · exact arch_mem_marks (Or.inl rfl) (Or.inl rfl)
    · exact arch_mem_marks (Or.inr rfl) (Or.inr rfl))) () ()

/-- The teardrop: the vertical arc over the closed curve `t ↦ (t (1 - t), t (1 - t) (1 - 2 t))`,
which leaves the marked point `(0, 0)` at height `0` and comes back to it at height `1`, as a
tangle with ends over the marked points. -/
def teardrop : StatedTangle (𝓡∂ 2) marks Unit :=
  arcTangle (isTangleParam_teardrop.mono marks_subset_boundary (by
    rintro j t (rfl | rfl)
    · exact arch_mem_marks (Or.inl rfl) (Or.inl (by simp [teardropCoord]))
    · exact arch_mem_marks (Or.inr rfl) (Or.inl (by simp [teardropCoord])))) () ()

/-- The points of the vertical band over an arch: the points `((t (1 - t), g t), η t + r s)` of
the thickened half-plane with `0 ≤ t ≤ 1` and `-1 ≤ s ≤ 1`. -/
theorem arcTangle_arch_fst {X : Set (EuclideanHalfSpace 2)} {L : Type*} {g η : ℝ → ℝ} {r : ℝ}
    (h : IsTangleParam (𝓡∂ 2) X (fun i : Fin 0 => i.elim0)
      (fun _ : Fin 1 => verticalBand (arch g) η r)) (ε₁ ε₂ : L) :
    (arcTangle h ε₁ ε₂).1.1 = {p | ∃ t ∈ Icc (0 : ℝ) 1, ∃ s ∈ Icc (-1 : ℝ) 1,
      p.1.val 0 = t * (1 - t) ∧ p.1.val 1 = g t ∧ p.2 = η t + r * s} := by
  change bandSystemSet _ _ = _
  rw [bandSystemSet_fin_zero_one]
  ext p
  constructor
  · rintro ⟨⟨t, s⟩, ⟨ht, hs⟩, rfl⟩
    have h0 : 0 ≤ t * (1 - t) := mul_nonneg ht.1 (by linarith [ht.2])
    exact ⟨t, ht, s, hs, (arch_val_zero g t).trans (max_eq_left h0), arch_val_one g t, rfl⟩
  · rintro ⟨t, ht, s, hs, e0, e1, e2⟩
    have h0 : 0 ≤ t * (1 - t) := mul_nonneg ht.1 (by linarith [ht.2])
    refine ⟨(t, s), ⟨ht, hs⟩, Prod.ext ?_ e2.symm⟩
    apply EuclideanHalfSpace.ext
    ext i
    fin_cases i
    · exact ((arch_val_zero g t).trans (max_eq_left h0)).trans e0.symm
    · exact (arch_val_one g t).trans e1.symm

/-- The U-turn has one end over each of the two marked points. -/
theorem uTurn_hasSimpleEnds (h₀ h₁ : ℝ) (hh : 1 < |h₀ - h₁|) : (uTurn h₀ h₁ hh).HasSimpleEnds := by
  have : T2Space (EuclideanHalfSpace 2) :=
    inferInstanceAs (T2Space {x : EuclideanSpace ℝ (Fin 2) // 0 ≤ x 0})
  refine (StatedTangle.hasSimpleEnds_iff (σ := fun _ b => bif b then () else ())
    ((isTangleParam_uTurn hh).mono marks_subset_boundary
    (by
      rintro j t (rfl | rfl)
      · exact arch_mem_marks (Or.inl rfl) (Or.inl rfl)
      · exact arch_mem_marks (Or.inr rfl) (Or.inr rfl))) rfl).2 ?_
  rintro ⟨j, b⟩ ⟨j', b'⟩ h
  have hj : j = j' := Subsingleton.elim _ _
  subst hj
  cases b <;> cases b'
  · rfl
  · exact absurd h connectedComponentIn_marks_ne
  · exact absurd h.symm connectedComponentIn_marks_ne
  · rfl

/-- The family of curves `u ↦ (t ↦ (u t (1 - t), Y (t, u)))` at the heights `η t`, as a map of the
plane of the parameters `(t, u)` to the thickened half-plane.  For `u = 1` and `Y (t, 1) = g t` it
is the arch of `g`; for `u = 0` it runs over the boundary line. -/
def archDisc (Y : ℝ × ℝ → ℝ) (η : ℝ → ℝ) : ℝ × ℝ → EuclideanHalfSpace 2 × ℝ :=
  band (fun p => p.2 * (p.1 * (1 - p.1))) Y (fun p => η p.1)

/-- The first coordinate of the curves of `Skein.MarkedHalfPlane.archDisc` is non-negative on the
unit square. -/
theorem archDisc_nonneg {p : ℝ × ℝ} (hp : p ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) :
    0 ≤ p.2 * (p.1 * (1 - p.1)) :=
  mul_nonneg hp.2.1 (mul_nonneg hp.1.1 (by linarith [hp.1.2]))

/-- The map `Skein.MarkedHalfPlane.archDisc` is continuous on the unit square. -/
theorem continuousOn_archDisc {Y : ℝ × ℝ → ℝ} {η : ℝ → ℝ}
    (hY : ContinuousOn Y (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1)) (hη : Continuous η) :
    ContinuousOn (archDisc Y η) (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) := by
  refine (contMDiffOn_band (n := 0) ?_ (contDiffOn_zero.2 hY) ?_
    fun q hq => archDisc_nonneg hq).continuousOn
  · exact contDiffOn_zero.2 (by fun_prop)
  · exact contDiffOn_zero.2 (by fun_prop)

/-- For `u = 1` the curve of `Skein.MarkedHalfPlane.archDisc` is the middle line of the vertical
band over the arch of `g`. -/
theorem archDisc_top {Y : ℝ × ℝ → ℝ} {g η : ℝ → ℝ} (r : ℝ) {t : ℝ} (hY : Y (t, 1) = g t) :
    archDisc Y η (t, 1) = verticalBand (arch g) η r (t, 0) := by
  simp only [archDisc, band, verticalBand, arch_eq_pt, hY, one_mul, mul_zero, add_zero]

/-- The curves of `Skein.MarkedHalfPlane.archDisc` have the end points of the arch of `g`, as soon
as `Y (0, u) = g 0` and `Y (1, u) = g 1`. -/
theorem archDisc_side {Y : ℝ × ℝ → ℝ} {g η : ℝ → ℝ} (r : ℝ) {u : ℝ} (h0 : Y (0, u) = g 0)
    (h1 : Y (1, u) = g 1) :
    archDisc Y η (0, u) = verticalBand (arch g) η r (0, 0) ∧
      archDisc Y η (1, u) = verticalBand (arch g) η r (1, 0) := by
  constructor
  · simp only [archDisc, band, verticalBand, arch_eq_pt, h0, mul_zero, add_zero, zero_mul]
  · simp only [archDisc, band, verticalBand, arch_eq_pt, h1, mul_zero, add_zero, sub_self]

/-- The map `Skein.MarkedHalfPlane.archDisc` is injective on the unit square, apart from sending
each of the two sides `t = 0` and `t = 1` to one point, when the height function is injective. -/
theorem archDisc_injOn {Y : ℝ × ℝ → ℝ} {η : ℝ → ℝ} (hη : Function.Injective η) {p p' : ℝ × ℝ}
    (hp : p ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) (hp' : p' ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1)
    (h : archDisc Y η p = archDisc Y η p') : p = p' ∨ (p.1 = p'.1 ∧ (p.1 = 0 ∨ p.1 = 1)) := by
  obtain ⟨hx, -, hz⟩ := (band_eq_iff (x := fun p : ℝ × ℝ => p.2 * (p.1 * (1 - p.1))) (y := Y)
    (z := fun p => η p.1) (archDisc_nonneg hp) (archDisc_nonneg hp')).1 h
  have ht : p.1 = p'.1 := hη hz
  by_cases h0 : p.1 * (1 - p.1) = 0
  · right
    refine ⟨ht, ?_⟩
    rcases mul_eq_zero.1 h0 with h0 | h0
    · exact Or.inl h0
    · exact Or.inr (by linarith)
  · left
    rw [← ht] at hx
    exact Prod.ext ht (mul_right_cancel₀ h0 hx)

/-- **The teardrop bounds a disc.**  The teardrop tangle is the union of the empty tangle and an
arc which, together with the vertical segment between its end points over the marked point
`(0, 0)`, bounds a disc: the curves `t ↦ (u t (1 - t), u t (1 - t) (1 - 2 t))`, `0 ≤ u ≤ 1`, at
the heights of the arc, sweep it out. -/
theorem exists_teardrop_disc :
    ∃ (n m : ℕ) (c : Fin n → ℝ × ℝ → EuclideanHalfSpace 2 × ℝ)
      (a : Fin m → ℝ × ℝ → EuclideanHalfSpace 2 × ℝ) (σ : Fin m → Bool → Unit) (j : Fin m)
      (D : ℝ × ℝ → EuclideanHalfSpace 2 × ℝ),
      IsTangleParam (𝓡∂ 2) marks c a ∧ teardrop.1 = (bandSystemSet c a, bandEnds a σ) ∧
      (StatedTangle.empty (𝓡∂ 2) marks Unit).1 =
        (bandSystemSet c a \ a j '' bandRect, fun l => bandEnds a σ l \ a j '' bandRect) ∧
      ContinuousOn D (Icc 0 1 ×ˢ Icc 0 1) ∧
      (∀ t ∈ Icc (0 : ℝ) 1, D (t, 1) = a j (t, 0) ∧ (D (t, 0)).1 ∈ marks) ∧
      (∀ u ∈ Icc (0 : ℝ) 1, D (0, u) = a j (0, 0) ∧ D (1, u) = a j (1, 0)) ∧
      (∀ p ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1, ∀ p' ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1,
        D p = D p' → p = p' ∨ (p.1 = p'.1 ∧ (p.1 = 0 ∨ p.1 = 1))) ∧
      Disjoint (D '' (Icc 0 1 ×ˢ Icc 0 1)) (StatedTangle.empty (𝓡∂ 2) marks Unit).1.1 := by
  refine ⟨0, 1, fun i => i.elim0,
    fun _ => verticalBand (arch teardropCoord) (fun t => 0 + (1 - 0) * t) (1 / 4),
    fun _ b => bif b then () else (), 0,
    archDisc (fun p => p.2 * teardropCoord p.1) (fun t => 0 + (1 - 0) * t),
    isTangleParam_teardrop.mono marks_subset_boundary (by
      rintro j t (rfl | rfl)
      · exact arch_mem_marks (Or.inl rfl) (Or.inl (by simp [teardropCoord]))
      · exact arch_mem_marks (Or.inr rfl) (Or.inl (by simp [teardropCoord]))), rfl, ?_, ?_, ?_, ?_,
    ?_, ?_⟩
  · refine Prod.ext ?_ (funext fun l => ?_)
    · change (∅ : Set _) = _
      rw [bandSystemSet_fin_zero_one, sdiff_self]
    · change (∅ : Set _) = bandEnds _ _ l \ _
      symm
      rw [sdiff_eq_empty]
      rintro p ⟨j, s, hs, ⟨-, rfl⟩ | ⟨-, rfl⟩⟩
      · exact ⟨(0, s), ⟨⟨le_rfl, zero_le_one⟩, hs⟩, rfl⟩
      · exact ⟨(1, s), ⟨⟨zero_le_one, le_rfl⟩, hs⟩, rfl⟩
  · refine continuousOn_archDisc ?_ (by fun_prop)
    exact (continuous_snd.mul (contDiff_teardropCoord.continuous.comp continuous_fst)).continuousOn
  · intro t _
    refine ⟨archDisc_top _ (one_mul _), ?_⟩
    simp only [archDisc, band, zero_mul]
    exact ⟨by rw [pt_val_zero, max_self], Or.inl (pt_val_one 0 0)⟩
  · intro u _
    exact archDisc_side _ (by simp [teardropCoord]) (by simp [teardropCoord])
  · intro p hp p' hp' h
    exact archDisc_injOn (fun t t' e => by simpa using e) hp hp' h
  · exact disjoint_bot_right

end Skein.MarkedHalfPlane

/-! ## Removing a band from a tangle of two bands -/

namespace Skein

section Remove

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S] [ChartedSpace H S]
  {X : Set S} {L : Type*} {n : ℕ} {c : Fin n → ℝ × ℝ → S × ℝ}

/-- Some of the rectangles of a boundary tangle, with all its annuli, form a boundary tangle. -/
theorem IsTangleParam.comp_injective {m m' : ℕ} {a : Fin m → ℝ × ℝ → S × ℝ}
    (h : IsTangleParam I X c a) {f : Fin m' → Fin m} (hf : Function.Injective f) :
    IsTangleParam I X c fun j => a (f j) := by
  obtain ⟨⟨h1, h2, h3, h4, h5, h6⟩, h7, h8, h9⟩ := h
  have hsub : arcBandSet (fun j => a (f j)) ⊆ arcBandSet a := by
    intro x hx
    obtain ⟨j, hj⟩ := mem_iUnion.1 hx
    exact mem_iUnion.2 ⟨f j, hj⟩
  have hsub' : bandSystemSet c (fun j => a (f j)) ⊆ bandSystemSet c a :=
    union_subset_union_right _ hsub
  refine ⟨⟨h1, fun j => h2 (f j), fun j => h3 (f j), fun j j' p hp p' hp' e => ?_,
    fun j => h5 (f j), h6.mono_right hsub⟩, fun j => h7 (f j), fun j => h8 (f j),
    fun p hp q hq => h9 p (hsub' hp) q (hsub' hq)⟩
  obtain ⟨e1, e2⟩ := h4 (f j) (f j') p hp p' hp' e
  exact ⟨hf e1, e2⟩

variable {a : Fin 2 → ℝ × ℝ → S × ℝ}

/-- The bands of a boundary tangle with two rectangles, without the first rectangle, are the
bands of the tangle of its annuli and its second rectangle. -/
theorem IsTangleParam.bandSystemSet_sdiff_zero (h : IsTangleParam I X c a) :
    bandSystemSet c a \ a 0 '' bandRect = bandSystemSet c fun _ : Fin 1 => a 1 := by
  obtain ⟨⟨-, -, -, h4, -, h6⟩, -⟩ := h
  ext x
  simp only [bandSystemSet, arcBandSet, mem_sdiff, mem_union, mem_iUnion, Fin.exists_fin_two,
    exists_const]
  constructor
  · rintro ⟨hc | h0 | h1, hx⟩
    · exact Or.inl hc
    · exact absurd h0 hx
    · exact Or.inr h1
  · rintro (hc | ⟨p, hp, rfl⟩)
    · refine ⟨Or.inl hc, fun h0 => ?_⟩
      exact disjoint_left.1 h6 hc (mem_iUnion.2 ⟨0, h0⟩)
    · refine ⟨Or.inr (Or.inr ⟨p, hp, rfl⟩), ?_⟩
      rintro ⟨p', hp', e⟩
      exact zero_ne_one (h4 0 1 p' hp' p hp e).1

/-- The ends of a boundary tangle with two rectangles which do not lie on the first rectangle
are the ends of its second rectangle. -/
theorem IsTangleParam.bandEnds_sdiff_zero (h : IsTangleParam I X c a) (σ : Fin 2 → Bool → L)
    (l : L) :
    bandEnds a σ l \ a 0 '' bandRect = bandEnds (fun _ : Fin 1 => a 1) (fun _ => σ 1) l := by
  obtain ⟨⟨-, -, -, h4, -, -⟩, -⟩ := h
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  ext x
  simp only [bandEnds, mem_sdiff, mem_ofPred_eq, Fin.exists_fin_two, exists_const]
  constructor
  · rintro ⟨⟨s, hs, ⟨-, rfl⟩ | ⟨-, rfl⟩⟩ | ⟨s, hs, hx⟩, hx0⟩
    · exact absurd ⟨(0, s), ⟨h0, hs⟩, rfl⟩ hx0
    · exact absurd ⟨(1, s), ⟨h1, hs⟩, rfl⟩ hx0
    · exact ⟨s, hs, hx⟩
  · rintro ⟨s, hs, hx⟩
    refine ⟨Or.inr ⟨s, hs, hx⟩, ?_⟩
    rintro ⟨p', hp', e⟩
    rcases hx with ⟨-, rfl⟩ | ⟨-, rfl⟩
    · exact zero_ne_one (h4 0 1 p' hp' (0, s) ⟨h0, hs⟩ e).1
    · exact zero_ne_one (h4 0 1 p' hp' (1, s) ⟨h1, hs⟩ e).1

end Remove

end Skein

/-! ## A crossing of two arcs of the half-plane and its two smoothings -/

namespace Skein.HalfPlaneCrossing

open HalfPlaneBand

/-! ### Cutoffs -/

/-- A cutoff function: it is positive exactly on the open interval `(p, q)` and equal to `1` on
`[p + 1, q - 1]`. -/
def cut (p q w : ℝ) : ℝ :=
  Real.smoothTransition (w - p) * Real.smoothTransition (q - w)

/-- The cutoff function is smooth. -/
theorem contDiff_cut (p q : ℝ) : ContDiff ℝ ∞ (cut p q) :=
  (Real.smoothTransition.contDiff.comp (contDiff_id.sub contDiff_const)).mul
    (Real.smoothTransition.contDiff.comp (contDiff_const.sub contDiff_id))

/-- The cutoff function is nonnegative. -/
theorem cut_nonneg (p q w : ℝ) : 0 ≤ cut p q w :=
  mul_nonneg (Real.smoothTransition.nonneg _) (Real.smoothTransition.nonneg _)

/-- The cutoff function vanishes exactly outside the open interval `(p, q)`. -/
theorem cut_eq_zero_iff {p q w : ℝ} : cut p q w = 0 ↔ w ≤ p ∨ q ≤ w := by
  rw [cut, mul_eq_zero, Real.smoothTransition.zero_iff_nonpos,
    Real.smoothTransition.zero_iff_nonpos, sub_nonpos, sub_nonpos]

/-- Away from the right end of the interval the cutoff function is its left factor. -/
theorem cut_eq_left {p q w : ℝ} (h : w ≤ q - 1) :
    cut p q w = Real.smoothTransition (w - p) := by
  rw [cut, Real.smoothTransition.one_of_one_le (x := q - w) (by linarith), mul_one]

/-- Away from the left end of the interval the cutoff function is its right factor. -/
theorem cut_eq_right {p q w : ℝ} (h : p + 1 ≤ w) :
    cut p q w = Real.smoothTransition (q - w) := by
  rw [cut, Real.smoothTransition.one_of_one_le (x := w - p) (by linarith), one_mul]

/-- The cutoff function is `1` on `[p + 1, q - 1]`. -/
theorem cut_eq_one {p q w : ℝ} (h1 : p + 1 ≤ w) (h2 : w ≤ q - 1) : cut p q w = 1 := by
  rw [cut_eq_left h2, Real.smoothTransition.one_of_one_le (x := w - p) (by linarith)]

/-- Reflecting the variable reflects the interval of the cutoff function. -/
theorem cut_neg (p q w : ℝ) : cut p q (-w) = cut (-q) (-p) w := by
  rw [cut, cut, mul_comm]
  congr 2 <;> ring

/-- The cutoff function is at most `1`. -/
theorem cut_le_one (p q w : ℝ) : cut p q w ≤ 1 :=
  mul_le_one₀ (Real.smoothTransition.le_one _) (Real.smoothTransition.nonneg _)
    (Real.smoothTransition.le_one _)

/-! ### Curves of the half-plane and the ribbons over them -/

/-- The affine parameter: `param p q t` runs from `p` to `q` as `t` runs from `0` to `1`. -/
def param (p q t : ℝ) : ℝ :=
  p + (q - p) * t

/-- The affine parameter starts at `p`. -/
theorem param_zero (p q : ℝ) : param p q 0 = p := by simp [param]

/-- The affine parameter ends at `q`. -/
theorem param_one (p q : ℝ) : param p q 1 = q := by simp [param]

/-- The affine parameter stays between its end values. -/
theorem param_mem_Icc {p q : ℝ} (h : p ≤ q) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    param p q t ∈ Icc p q :=
  ⟨by unfold param; nlinarith [ht.1], by unfold param; nlinarith [ht.2]⟩

/-- The affine parameter is injective. -/
theorem param_injective {p q : ℝ} (h : p < q) : Function.Injective (param p q) := by
  intro t t' e
  unfold param at e
  have h' : (q - p) * t = (q - p) * t' := by linarith
  exact mul_left_cancel₀ (sub_pos.2 h).ne' h'

/-- Every value between the end values is taken by the affine parameter on `[0, 1]`. -/
theorem exists_param_eq {p q : ℝ} (h : p < q) {w : ℝ} (hw : w ∈ Icc p q) :
    ∃ t ∈ Icc (0 : ℝ) 1, param p q t = w := by
  have hqp : 0 < q - p := sub_pos.2 h
  refine ⟨(w - p) / (q - p), ⟨div_nonneg (by linarith [hw.1]) hqp.le, ?_⟩, ?_⟩
  · rw [div_le_one hqp]
    linarith [hw.2]
  · unfold param
    field_simp
    ring

/-- The affine parameter is smooth. -/
theorem contDiff_param (p q : ℝ) : ContDiff ℝ ∞ (param p q) :=
  contDiff_const.add (contDiff_const.mul contDiff_id)

/-- The affine parameter has the derivative `q - p`. -/
theorem hasDerivAt_param (p q t : ℝ) : HasDerivAt (param p q) (q - p) t := by
  have h : HasDerivAt (fun s : ℝ => p + (q - p) * s) ((q - p) * 1) t :=
    ((hasDerivAt_id' t).const_mul (q - p)).const_add p
  rw [mul_one] at h
  exact h

/-- The curve `t ↦ (X w * cut p q w, Y w)` of the half-plane, where `w = param p q t`.  For
`X > 0` and `t ∈ [0, 1]` it runs from the boundary point `(0, Y p)` to the boundary point
`(0, Y q)` through the open half-plane. -/
def curve (X Y : ℝ → ℝ) (p q t : ℝ) : EuclideanHalfSpace 2 :=
  pt (X (param p q t) * cut p q (param p q t)) (Y (param p q t))

section Curve

variable {X Y : ℝ → ℝ} {p q : ℝ}

/-- The first coordinate of a point of the curve. -/
theorem curve_val_zero (hX0 : ∀ w, 0 ≤ X w) (t : ℝ) :
    (curve X Y p q t).val 0 = X (param p q t) * cut p q (param p q t) := by
  rw [curve, pt_val_zero, max_eq_left (mul_nonneg (hX0 _) (cut_nonneg _ _ _))]

/-- The second coordinate of a point of the curve. -/
theorem curve_val_one (t : ℝ) : (curve X Y p q t).val 1 = Y (param p q t) := by
  rw [curve, pt_val_one]

/-- The curve is smooth. -/
theorem contMDiff_curve (hX : ContDiff ℝ ∞ X) (hX0 : ∀ w, 0 ≤ X w) (hY : ContDiff ℝ ∞ Y)
    (p q : ℝ) : ContMDiff 𝓘(ℝ, ℝ) (𝓡∂ 2) ∞ (curve X Y p q) := by
  have hp := contDiff_param p q
  have h := contMDiffOn_pt (E' := ℝ) (n := ∞) (T := univ)
    (x := fun t => X (param p q t) * cut p q (param p q t)) (y := fun t => Y (param p q t))
    ((hX.comp hp).mul ((contDiff_cut p q).comp hp)).contDiffOn (hY.comp hp).contDiffOn
    (fun t _ => mul_nonneg (hX0 _) (cut_nonneg _ _ _))
  exact contMDiffOn_univ.1 h

/-- The curve has nonzero velocity at a point where the derivative of one of its two coordinate
functions does not vanish. -/
theorem mfderivWithin_curve_ne_zero (hX : ContDiff ℝ ∞ X) (hX0 : ∀ w, 0 ≤ X w)
    (hY : ContDiff ℝ ∞ Y) (hpq : p < q) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1)
    (h : deriv (fun w => X w * cut p q w) (param p q t) ≠ 0 ∨ deriv Y (param p q t) ≠ 0) :
    mfderivWithin 𝓘(ℝ, ℝ) (𝓡∂ 2) (curve X Y p q) (Icc 0 1) t ≠ 0 := by
  have hd := ((contMDiff_curve hX hX0 hY p q).mdifferentiable (by simp) t).mdifferentiableWithinAt
    (s := Icc (0 : ℝ) 1)
  have hu := uniqueDiffOn_Icc zero_lt_one t ht
  have hqp : q - p ≠ 0 := (sub_pos.2 hpq).ne'
  rcases h with h | h
  · refine Manifold.mfderivWithin_ne_zero_of_comp
      (c := deriv (fun w => X w * cut p q w) (param p q t) * (q - p))
      (π := fun y : EuclideanHalfSpace 2 => y.val 0)
      (Manifold.mdifferentiableAt_halfSpace_coord 0 _) hd hu ?_ (mul_ne_zero h hqp)
    have hF : DifferentiableAt ℝ (fun w => X w * cut p q w) (param p q t) :=
      ((hX.mul (contDiff_cut p q)).differentiable (by simp)) _
    have h1 : HasDerivAt (fun s => X (param p q s) * cut p q (param p q s))
        (deriv (fun w => X w * cut p q w) (param p q t) * (q - p)) t :=
      hF.hasDerivAt.comp t (hasDerivAt_param p q t)
    refine h1.hasDerivWithinAt.congr (fun s _ => ?_) ?_
    · exact curve_val_zero hX0 s
    · exact curve_val_zero hX0 t
  · refine Manifold.mfderivWithin_ne_zero_of_comp (c := deriv Y (param p q t) * (q - p))
      (π := fun y : EuclideanHalfSpace 2 => y.val 1)
      (Manifold.mdifferentiableAt_halfSpace_coord 1 _) hd hu ?_ (mul_ne_zero h hqp)
    have hF : DifferentiableAt ℝ Y (param p q t) := (hY.differentiable (by simp)) _
    have h1 : HasDerivAt (fun s => Y (param p q s)) (deriv Y (param p q t) * (q - p)) t :=
      hF.hasDerivAt.comp t (hasDerivAt_param p q t)
    refine h1.hasDerivWithinAt.congr (fun s _ => ?_) ?_
    · exact curve_val_one s
    · exact curve_val_one t

/-- For `X > 0` the curve meets the boundary of the half-plane exactly at `t = 0` and
`t = 1`. -/
theorem curve_mem_boundary_iff (hX0 : ∀ w, 0 < X w) (hpq : p < q) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) :
    curve X Y p q t ∈ (𝓡∂ 2).boundary (EuclideanHalfSpace 2) ↔ t = 0 ∨ t = 1 := by
  rw [curve, pt_mem_boundary_iff]
  have hqp : 0 < q - p := sub_pos.2 hpq
  constructor
  · intro h
    have h0 : cut p q (param p q t) = 0 := by
      have h1 := cut_nonneg p q (param p q t)
      have h2 := hX0 (param p q t)
      nlinarith
    rcases cut_eq_zero_iff.1 h0 with h3 | h3
    · left
      unfold param at h3
      nlinarith [ht.1]
    · right
      unfold param at h3
      nlinarith [ht.2]
  · rintro (rfl | rfl)
    · rw [param_zero, cut_eq_zero_iff.2 (Or.inl le_rfl), mul_zero]
    · rw [param_one, cut_eq_zero_iff.2 (Or.inr le_rfl), mul_zero]

end Curve

/-! ### Ribbons -/

/-- The ribbon of half-width `1/4` standing vertically over the curve
`w ↦ (X w * cut p q w, Y w)`, `p ≤ w ≤ q`, of the half-plane, with its middle line at the
height `H w`. -/
def ribbon (X Y H : ℝ → ℝ) (p q : ℝ) : Set (EuclideanHalfSpace 2 × ℝ) :=
  {x | ∃ w ∈ Icc p q, x.1.val 0 = X w * cut p q w ∧ x.1.val 1 = Y w ∧ |x.2 - H w| ≤ 1 / 4}

/-- The band of the ribbon: the vertical band over the curve, with the height function `H`
read in the affine parameter. -/
def ribbonBand (X Y H : ℝ → ℝ) (p q : ℝ) : ℝ × ℝ → EuclideanHalfSpace 2 × ℝ :=
  verticalBand (curve X Y p q) (fun t => H (param p q t)) (1 / 4)

/-- The point of parameter `(t, s)` of the band of a ribbon. -/
theorem ribbonBand_apply (X Y H : ℝ → ℝ) (p q t s : ℝ) :
    ribbonBand X Y H p q (t, s) = (curve X Y p q t, H (param p q t) + 1 / 4 * s) := rfl

/-- The band of a ribbon sweeps out the ribbon. -/
theorem image_ribbonBand {X Y H : ℝ → ℝ} {p q : ℝ} (hX0 : ∀ w, 0 ≤ X w) (hpq : p < q) :
    ribbonBand X Y H p q '' bandRect = ribbon X Y H p q := by
  rw [ribbonBand, image_verticalBand_bandRect _ _ (by norm_num : (0 : ℝ) < 1 / 4)]
  ext x
  constructor
  · rintro ⟨t, ht, e, hx⟩
    refine ⟨param p q t, param_mem_Icc hpq.le ht, ?_, ?_, hx⟩
    · rw [e, curve_val_zero hX0]
    · rw [e, curve_val_one]
  · rintro ⟨w, hw, e0, e1, hx⟩
    obtain ⟨t, ht, rfl⟩ := exists_param_eq hpq hw
    refine ⟨t, ht, ?_, hx⟩
    apply EuclideanHalfSpace.ext
    ext i
    fin_cases i
    · exact e0.trans (curve_val_zero hX0 t).symm
    · exact e1.trans (curve_val_one t).symm

/-- **Ribbons over curves of the half-plane form a boundary tangle.**  Let the curves
`w ↦ (X j w * cut (p j) (q j) w, Y j w)`, `p j ≤ w ≤ q j`, with `X j > 0`, have nonzero velocity,
let them carry the height functions `H j`, and assume that where two of the curves cross, or one
crosses itself, the heights differ by more than `1/2`, and that the heights of any two distinct
end points differ by more than `1/2`.  Then the ribbons of half-width `1/4` over these curves
parametrise a boundary tangle, for every end locus containing the end points. -/
theorem isTangleParam_ribbonBand {m : ℕ} {X Y H : Fin m → ℝ → ℝ} {p q : Fin m → ℝ}
    {Z : Set (EuclideanHalfSpace 2)}
    (hX : ∀ j, ContDiff ℝ ∞ (X j)) (hX0 : ∀ j w, 0 < X j w) (hY : ∀ j, ContDiff ℝ ∞ (Y j))
    (hH : ∀ j, ContDiff ℝ ∞ (H j)) (hpq : ∀ j, p j < q j)
    (hvel : ∀ j, ∀ w ∈ Icc (p j) (q j),
      deriv (fun w => X j w * cut (p j) (q j) w) w ≠ 0 ∨ deriv (Y j) w ≠ 0)
    (hinj : ∀ j j', ∀ w ∈ Icc (p j) (q j), ∀ w' ∈ Icc (p j') (q j'),
      X j w * cut (p j) (q j) w = X j' w' * cut (p j') (q j') w' → Y j w = Y j' w' →
      (j = j' ∧ w = w') ∨ 1 / 2 < |H j w - H j' w'|)
    (hend : ∀ j j', ∀ w ∈ ({p j, q j} : Set ℝ), ∀ w' ∈ ({p j', q j'} : Set ℝ),
      (j = j' ∧ w = w') ∨ 1 / 2 < |H j w - H j' w'|)
    (hZ : ∀ j, pt 0 (Y j (p j)) ∈ Z ∧ pt 0 (Y j (q j)) ∈ Z)
    (c : Fin 0 → ℝ × ℝ → EuclideanHalfSpace 2 × ℝ) :
    IsTangleParam (𝓡∂ 2) Z c (fun j => ribbonBand (X j) (Y j) (H j) (p j) (q j)) := by
  have hhalf : (1 / 4 : ℝ) + 1 / 4 = 1 / 2 := by norm_num
  refine isTangleParam_verticalArcs (γ := fun j => curve (X j) (Y j) (p j) (q j))
    (η := fun j t => H j (param (p j) (q j) t)) (r := fun _ => 1 / 4)
    (isBandFamily_fin_zero _ c) ?_
    (fun j => (contMDiff_curve (hX j) (fun w => (hX0 j w).le) (hY j) _ _).contMDiffOn) ?_
    (fun j => ((hH j).comp (contDiff_param _ _)).contDiffOn) (fun _ => by norm_num) ?_
    (fun j t ht => curve_mem_boundary_iff (hX0 j) (hpq j) ht) ?_ ?_
  · rw [bandSet_fin_zero]
    exact disjoint_bot_left
  · intro j t ht
    exact mfderivWithin_curve_ne_zero (hX j) (fun w => (hX0 j w).le) (hY j) (hpq j) ht
      (hvel j _ (param_mem_Icc (hpq j).le ht))
  · intro j j' t ht t' ht' e
    have e0 := congrArg (fun y : EuclideanHalfSpace 2 => y.val 0) e
    have e1 := congrArg (fun y : EuclideanHalfSpace 2 => y.val 1) e
    simp only [curve_val_zero (fun w => (hX0 j w).le), curve_val_zero (fun w => (hX0 j' w).le),
      curve_val_one] at e0 e1
    rcases hinj j j' _ (param_mem_Icc (hpq j).le ht) _ (param_mem_Icc (hpq j').le ht') e0 e1
      with ⟨rfl, h⟩ | h
    · exact Or.inl ⟨rfl, param_injective (hpq j) h⟩
    · right
      rw [hhalf]
      exact h
  · intro j
    constructor
    · have := (hZ j).1
      rwa [curve, param_zero, cut_eq_zero_iff.2 (Or.inl le_rfl), mul_zero]
    · have := (hZ j).2
      rwa [curve, param_one, cut_eq_zero_iff.2 (Or.inr le_rfl), mul_zero]
  · intro j j' t ht t' ht' _
    have hw : param (p j) (q j) t ∈ ({p j, q j} : Set ℝ) := by
      rcases ht with rfl | rfl
      · exact Or.inl (param_zero _ _)
      · exact Or.inr (param_one _ _)
    have hw' : param (p j') (q j') t' ∈ ({p j', q j'} : Set ℝ) := by
      rcases ht' with rfl | rfl
      · exact Or.inl (param_zero _ _)
      · exact Or.inr (param_one _ _)
    rcases hend j j' _ hw _ hw' with ⟨rfl, h⟩ | h
    · exact Or.inl ⟨rfl, param_injective (hpq j) h⟩
    · right
      rw [hhalf]
      exact h

/-! ### The coordinate ball -/

/-- A chart of the open half-plane by the plane: the point `(u, v)` goes to
`(exp (u - v), u + v)`.  It carries the first coordinate axis to the graph `x₀ = exp x₁` and the
second to the graph `x₀ = exp (-x₁)`. -/
def crossChart (q : EuclideanSpace ℝ (Fin 2)) : EuclideanHalfSpace 2 :=
  pt (Real.exp (q 0 - q 1)) (q 0 + q 1)

/-- The chart is smooth. -/
theorem contMDiff_crossChart : ContMDiff (𝓡 2) (𝓡∂ 2) ∞ crossChart := by
  have h := contMDiffOn_pt (E' := EuclideanSpace ℝ (Fin 2)) (n := ∞) (T := univ)
    (x := fun q => Real.exp (q 0 - q 1)) (y := fun q => q 0 + q 1)
    (by fun_prop) (by fun_prop) (fun q _ => (Real.exp_pos _).le)
  exact contMDiffOn_univ.1 h

/-- The differential of the chart. -/
theorem mfderiv_crossChart (x : EuclideanSpace ℝ (Fin 2)) :
    mfderiv (𝓡 2) (𝓡∂ 2) crossChart x =
      planeMap (Real.exp (x 0 - x 1) • (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2) -
          EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)))
        (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2) + EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)) := by
  have hx : HasFDerivWithinAt (fun q : EuclideanSpace ℝ (Fin 2) => Real.exp (q 0 - q 1))
      (Real.exp (x 0 - x 1) • (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2) -
        EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2))) univ x :=
    (((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).hasFDerivAt.sub
      (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).hasFDerivAt).exp).hasFDerivWithinAt
  have hy : HasFDerivWithinAt (fun q : EuclideanSpace ℝ (Fin 2) => q 0 + q 1)
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2) + EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2))
      univ x :=
    ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).hasFDerivAt.add
      (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).hasFDerivAt).hasFDerivWithinAt
  have h := hasMFDerivWithinAt_pt (mem_univ x) hx hy (fun q _ => (Real.exp_pos _).le)
  exact (hasMFDerivWithinAt_univ.1 h).mfderiv

/-- The determinant of the differential of the chart. -/
theorem det_mfderiv_crossChart (x : EuclideanSpace ℝ (Fin 2)) :
    LinearMap.det ((planeMap (Real.exp (x 0 - x 1) • (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2) -
          EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)))
        (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2) + EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)) :
        EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)) :
        EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2)) =
      2 * Real.exp (x 0 - x 1) := by
  rw [← LinearMap.det_toMatrix (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis, Matrix.det_fin_two]
  simp [LinearMap.toMatrix_apply, planeMap_apply_zero, planeMap_apply_one]
  ring

/-- The chart preserves orientation. -/
theorem preserves_crossChart :
    (Manifold.Orientation.euclidean 2).Preserves halfPlaneOrientation crossChart := fun x =>
  Manifold.Orientation.preservesAt_of_det_mfderiv_pos rfl rfl (mfderiv_crossChart x)
    (by rw [det_mfderiv_crossChart]; exact mul_pos two_pos (Real.exp_pos _))

/-- The chart is injective. -/
theorem injective_crossChart : Function.Injective crossChart := by
  intro q q' h
  rw [crossChart, crossChart, pt_eq_iff, max_eq_left (Real.exp_pos _).le,
    max_eq_left (Real.exp_pos _).le] at h
  have h1 := Real.exp_injective h.1
  have h2 := h.2
  ext k
  fin_cases k
  · change q 0 = q' 0
    linarith
  · change q 1 = q' 1
    linarith

/-- An oriented coordinate ball of the thickened half-plane: the point `(u, v, z)` of `ℝ³` goes
to the point over `(exp (u - v), u + v)` at the height `z`. -/
def crossBall (p : EuclideanSpace ℝ (Fin 3)) : EuclideanHalfSpace 2 × ℝ :=
  (crossChart !₂[p 0, p 1], p 2)

/-- The map `crossBall` parametrises an oriented coordinate ball of the thickened half-plane. -/
theorem isOrientedBall_crossBall :
    IsOrientedBall (thickenedOrientation halfPlaneOrientation) crossBall :=
  isOrientedBall_surfaceChart contMDiff_crossChart preserves_crossChart
    injective_crossChart.injOn

/-- The point `(u, v, z)` of `ℝ³` lies in the standard ball when its three coordinates have
absolute value at most `3`. -/
theorem mk_mem_standardBall {u v z : ℝ} (hu : |u| ≤ 3) (hv : |v| ≤ 3) (hz : |z| ≤ 3) :
    (!₂[u, v, z] : EuclideanSpace ℝ (Fin 3)) ∈ standardBall := by
  intro k
  fin_cases k
  · exact hu
  · exact hv
  · exact hz

/-! ### Tangles of two ribbons -/

/-- Ribbons over two curves of the half-plane form a boundary tangle: the case of two curves of
`Skein.HalfPlaneCrossing.isTangleParam_ribbonBand`, with the conditions on crossings and on end
points split into the cases of one curve and of the two curves. -/
theorem isTangleParam_pair {X Y H : Fin 2 → ℝ → ℝ} {p q : Fin 2 → ℝ}
    {Z : Set (EuclideanHalfSpace 2)}
    (hX : ∀ j, ContDiff ℝ ∞ (X j)) (hX0 : ∀ j w, 0 < X j w) (hY : ∀ j, ContDiff ℝ ∞ (Y j))
    (hH : ∀ j, ContDiff ℝ ∞ (H j)) (hpq : ∀ j, p j < q j)
    (hvel : ∀ j, ∀ w ∈ Icc (p j) (q j),
      deriv (fun w => X j w * cut (p j) (q j) w) w ≠ 0 ∨ deriv (Y j) w ≠ 0)
    (hself : ∀ j, ∀ w ∈ Icc (p j) (q j), ∀ w' ∈ Icc (p j) (q j),
      X j w * cut (p j) (q j) w = X j w' * cut (p j) (q j) w' → Y j w = Y j w' →
      w = w' ∨ 1 / 2 < |H j w - H j w'|)
    (hcross : ∀ w ∈ Icc (p 0) (q 0), ∀ w' ∈ Icc (p 1) (q 1),
      X 0 w * cut (p 0) (q 0) w = X 1 w' * cut (p 1) (q 1) w' → Y 0 w = Y 1 w' →
      1 / 2 < |H 0 w - H 1 w'|)
    (hend : ∀ j, 1 / 2 < |H j (p j) - H j (q j)|)
    (hend' : ∀ w ∈ ({p 0, q 0} : Set ℝ), ∀ w' ∈ ({p 1, q 1} : Set ℝ), 1 / 2 < |H 0 w - H 1 w'|)
    (hZ : ∀ j, pt 0 (Y j (p j)) ∈ Z ∧ pt 0 (Y j (q j)) ∈ Z)
    (c : Fin 0 → ℝ × ℝ → EuclideanHalfSpace 2 × ℝ) :
    IsTangleParam (𝓡∂ 2) Z c (fun j => ribbonBand (X j) (Y j) (H j) (p j) (q j)) := by
  have hendj : ∀ j, ∀ w ∈ ({p j, q j} : Set ℝ), ∀ w' ∈ ({p j, q j} : Set ℝ),
      w = w' ∨ 1 / 2 < |H j w - H j w'| := by
    intro j w hw w' hw'
    rcases hw with rfl | rfl <;> rcases hw' with rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr (hend j)
    · right
      rw [abs_sub_comm]
      exact hend j
    · exact Or.inl rfl
  have h01 : ∀ j j' : Fin 2, j ≠ j' → (j = 0 ∧ j' = 1) ∨ (j = 1 ∧ j' = 0) := by decide
  refine isTangleParam_ribbonBand hX hX0 hY hH hpq hvel ?_ ?_ hZ c
  · intro j j' w hw w' hw' e0 e1
    obtain rfl | hj := eq_or_ne j j'
    · rcases hself j w hw w' hw' e0 e1 with h | h
      · exact Or.inl ⟨rfl, h⟩
      · exact Or.inr h
    · right
      obtain ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ := h01 j j' hj
      · exact hcross w hw w' hw' e0 e1
      · rw [abs_sub_comm]
        exact hcross w' hw' w hw e0.symm e1.symm
  · intro j j' w hw w' hw'
    obtain rfl | hj := eq_or_ne j j'
    · rcases hendj j w hw w' hw' with h | h
      · exact Or.inl ⟨rfl, h⟩
      · exact Or.inr h
    · right
      obtain ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ := h01 j j' hj
      · exact hend' w hw w' hw'
      · rw [abs_sub_comm]
        exact hend' w' hw' w hw

/-- An end segment: the vertical segment of half-length `1/4` over the boundary point `(0, y)`
of the half-plane, centred at the height `h`. -/
def endSeg (y h : ℝ) : Set (EuclideanHalfSpace 2 × ℝ) :=
  {x | x.1.val 0 = 0 ∧ x.1.val 1 = y ∧ |x.2 - h| ≤ 1 / 4}

/-- The end `t = 0` of the band of a ribbon is the end segment over `(0, Y p)` at the height
`H p`. -/
theorem exists_ribbonBand_zero_eq (X Y H : ℝ → ℝ) (p q : ℝ) (x : EuclideanHalfSpace 2 × ℝ) :
    (∃ s ∈ Icc (-1 : ℝ) 1, ribbonBand X Y H p q (0, s) = x) ↔ x ∈ endSeg (Y p) (H p) := by
  have hc : curve X Y p q 0 = pt 0 (Y p) := by
    rw [curve, param_zero, cut_eq_zero_iff.2 (Or.inl le_rfl), mul_zero]
  constructor
  · rintro ⟨s, hs, rfl⟩
    rw [ribbonBand_apply, hc, param_zero]
    refine ⟨by rw [pt_val_zero, max_self], pt_val_one _ _, ?_⟩
    rw [add_sub_cancel_left, abs_le]
    constructor <;> linarith [hs.1, hs.2]
  · rintro ⟨h0, h1, h2⟩
    rw [abs_le] at h2
    refine ⟨4 * (x.2 - H p), ⟨by linarith [h2.1], by linarith [h2.2]⟩, ?_⟩
    rw [ribbonBand_apply, hc, param_zero]
    refine Prod.ext ?_ (by simp only; ring)
    apply EuclideanHalfSpace.ext
    ext i
    fin_cases i
    · change (pt 0 (Y p)).val 0 = x.1.val 0
      rw [pt_val_zero, max_self, h0]
    · change (pt 0 (Y p)).val 1 = x.1.val 1
      rw [pt_val_one, h1]

/-- The end `t = 1` of the band of a ribbon is the end segment over `(0, Y q)` at the height
`H q`. -/
theorem exists_ribbonBand_one_eq (X Y H : ℝ → ℝ) (p q : ℝ) (x : EuclideanHalfSpace 2 × ℝ) :
    (∃ s ∈ Icc (-1 : ℝ) 1, ribbonBand X Y H p q (1, s) = x) ↔ x ∈ endSeg (Y q) (H q) := by
  have hc : curve X Y p q 1 = pt 0 (Y q) := by
    rw [curve, param_one, cut_eq_zero_iff.2 (Or.inr le_rfl), mul_zero]
  constructor
  · rintro ⟨s, hs, rfl⟩
    rw [ribbonBand_apply, hc, param_one]
    refine ⟨by rw [pt_val_zero, max_self], pt_val_one _ _, ?_⟩
    rw [add_sub_cancel_left, abs_le]
    constructor <;> linarith [hs.1, hs.2]
  · rintro ⟨h0, h1, h2⟩
    rw [abs_le] at h2
    refine ⟨4 * (x.2 - H q), ⟨by linarith [h2.1], by linarith [h2.2]⟩, ?_⟩
    rw [ribbonBand_apply, hc, param_one]
    refine Prod.ext ?_ (by simp only; ring)
    apply EuclideanHalfSpace.ext
    ext i
    fin_cases i
    · change (pt 0 (Y q)).val 0 = x.1.val 0
      rw [pt_val_zero, max_self, h0]
    · change (pt 0 (Y q)).val 1 = x.1.val 1
      rw [pt_val_one, h1]

section PairTangle

variable {L : Type*} {Z : Set (EuclideanHalfSpace 2)} {X Y H : Fin 2 → ℝ → ℝ} {p q : Fin 2 → ℝ}

/-- The stated tangle of two ribbons: the end `w = p j` of the `j`-th ribbon has the label
`σ j false` and its end `w = q j` the label `σ j true`. -/
def pairTangle (σ : Fin 2 → Bool → L)
    (h : IsTangleParam (𝓡∂ 2) Z (Fin.elim0 : Fin 0 → ℝ × ℝ → EuclideanHalfSpace 2 × ℝ)
      (fun j => ribbonBand (X j) (Y j) (H j) (p j) (q j))) : StatedTangle (𝓡∂ 2) Z L :=
  ⟨(bandSystemSet (Fin.elim0 : Fin 0 → ℝ × ℝ → EuclideanHalfSpace 2 × ℝ)
      (fun j => ribbonBand (X j) (Y j) (H j) (p j) (q j)),
    bandEnds (fun j => ribbonBand (X j) (Y j) (H j) (p j) (q j)) σ),
    ⟨0, 2, _, _, σ, h, rfl, rfl⟩⟩

variable (σ : Fin 2 → Bool → L)
  (h : IsTangleParam (𝓡∂ 2) Z (Fin.elim0 : Fin 0 → ℝ × ℝ → EuclideanHalfSpace 2 × ℝ)
    (fun j => ribbonBand (X j) (Y j) (H j) (p j) (q j)))

/-- The set of points of the tangle of two ribbons is the union of the two ribbons. -/
theorem pairTangle_fst (hX0 : ∀ j w, 0 ≤ X j w) (hpq : ∀ j, p j < q j) :
    (pairTangle σ h).1.1 =
      ribbon (X 0) (Y 0) (H 0) (p 0) (q 0) ∪ ribbon (X 1) (Y 1) (H 1) (p 1) (q 1) := by
  change bandSystemSet _ _ = _
  rw [bandSystemSet, bandSet_fin_zero, empty_union, arcBandSet]
  ext x
  simp only [mem_iUnion, Fin.exists_fin_two, mem_union]
  rw [image_ribbonBand (hX0 0) (hpq 0), image_ribbonBand (hX0 1) (hpq 1)]

/-- The ends with the label `l` of the tangle of two ribbons. -/
theorem mem_pairTangle_snd (l : L) (x : EuclideanHalfSpace 2 × ℝ) :
    x ∈ (pairTangle σ h).1.2 l ↔
      (σ 0 false = l ∧ x ∈ endSeg (Y 0 (p 0)) (H 0 (p 0))) ∨
      (σ 0 true = l ∧ x ∈ endSeg (Y 0 (q 0)) (H 0 (q 0))) ∨
      (σ 1 false = l ∧ x ∈ endSeg (Y 1 (p 1)) (H 1 (p 1))) ∨
      (σ 1 true = l ∧ x ∈ endSeg (Y 1 (q 1)) (H 1 (q 1))) := by
  have key : x ∈ (pairTangle σ h).1.2 l ↔ ∃ j,
      (σ j false = l ∧ x ∈ endSeg (Y j (p j)) (H j (p j))) ∨
      (σ j true = l ∧ x ∈ endSeg (Y j (q j)) (H j (q j))) := by
    constructor
    · rintro ⟨j, s, hs, ⟨e, rfl⟩ | ⟨e, rfl⟩⟩
      · exact ⟨j, Or.inl ⟨e, (exists_ribbonBand_zero_eq _ _ _ _ _ _).1 ⟨s, hs, rfl⟩⟩⟩
      · exact ⟨j, Or.inr ⟨e, (exists_ribbonBand_one_eq _ _ _ _ _ _).1 ⟨s, hs, rfl⟩⟩⟩
    · rintro ⟨j, ⟨e, hx⟩ | ⟨e, hx⟩⟩
      · obtain ⟨s, hs, rfl⟩ := (exists_ribbonBand_zero_eq (X j) _ _ _ (q j) _).2 hx
        exact ⟨j, s, hs, Or.inl ⟨e, rfl⟩⟩
      · obtain ⟨s, hs, rfl⟩ := (exists_ribbonBand_one_eq (X j) _ _ (p j) _ _).2 hx
        exact ⟨j, s, hs, Or.inr ⟨e, rfl⟩⟩
  rw [key, Fin.exists_fin_two, or_assoc]

end PairTangle

/-! ### Derivatives and values of the auxiliary functions -/

/-- The function `exp (-w) * cut p q w` has the derivative `-exp (-w)` on `(p + 1, q - 1)`. -/
theorem deriv_exp_neg_mul_cut {p q w : ℝ} (h1 : p + 1 < w) (h2 : w < q - 1) :
    deriv (fun w => Real.exp (-w) * cut p q w) w = -Real.exp (-w) := by
  have he : (fun w => Real.exp (-w) * cut p q w) =ᶠ[nhds w] fun w => Real.exp (-w) := by
    filter_upwards [Ioo_mem_nhds h1 h2] with v hv
    rw [cut_eq_one (by linarith [hv.1]) (by linarith [hv.2]), mul_one]
  rw [he.deriv_eq]
  have h := ((Real.hasDerivAt_exp (-w)).comp w (hasDerivAt_neg w)).deriv
  rw [mul_neg_one] at h
  exact h

/-- The rounded absolute value has derivative `1` on `(3/2, ∞)`. -/
theorem deriv_smoothAbs_of_lt {w : ℝ} (h : 3 / 2 < w) : deriv smoothAbs w = 1 := by
  have he : smoothAbs =ᶠ[nhds w] fun w => w := by
    filter_upwards [Ioi_mem_nhds h] with v hv
    have hv' : (3 / 2 : ℝ) < v := hv
    rw [smoothAbs_eq_abs_of_le (by rw [abs_of_pos (by linarith)]; exact hv'.le),
      abs_of_pos (by linarith)]
  rw [he.deriv_eq]
  exact (hasDerivAt_id' w).deriv

/-- The rounded absolute value has derivative `-1` on `(-∞, -3/2)`. -/
theorem deriv_smoothAbs_of_lt_neg {w : ℝ} (h : w < -(3 / 2)) : deriv smoothAbs w = -1 := by
  have he : smoothAbs =ᶠ[nhds w] fun w => -w := by
    filter_upwards [Iio_mem_nhds h] with v hv
    have hv' : v < -(3 / 2 : ℝ) := hv
    rw [smoothAbs_eq_abs_of_le (by rw [abs_of_neg (by linarith)]; linarith),
      abs_of_neg (by linarith)]
  rw [he.deriv_eq]
  exact (hasDerivAt_neg w).deriv

/-- The rounded absolute value of a number `w ≥ 3/2` is `w`. -/
theorem smoothAbs_of_ge {w : ℝ} (h : 3 / 2 ≤ w) : smoothAbs w = w := by
  rw [smoothAbs_eq_abs_of_le (by rw [abs_of_pos (by linarith)]; exact h),
    abs_of_pos (by linarith)]

/-- The rounded absolute value of a number `w ≤ -3/2` is `-w`. -/
theorem smoothAbs_of_le_neg {w : ℝ} (h : w ≤ -(3 / 2)) : smoothAbs w = -w := by
  rw [smoothAbs_eq_abs_of_le (by rw [abs_of_neg (by linarith)]; linarith),
    abs_of_neg (by linarith)]

/-- The hill function vanishes on `[3/2, ∞)`. -/
theorem hill_of_ge {w : ℝ} (h : 3 / 2 ≤ w) : hill w = 0 :=
  hill_of_one_le (by rw [abs_of_pos (by linarith)]; linarith)

/-- The hill function vanishes on `(-∞, -3/2]`. -/
theorem hill_of_le_neg {w : ℝ} (h : w ≤ -(3 / 2)) : hill w = 0 :=
  hill_of_one_le (by rw [abs_of_neg (by linarith)]; linarith)

/-! ### Tangles of two ribbons with ends over different boundary points -/

/-- Two points of one connected component of a set of the half-plane have the same second
coordinate, when the second coordinates of the points of the set take countably many values. -/
theorem val_one_eq_of_mem_connectedComponentIn {Z : Set (EuclideanHalfSpace 2)}
    (hZ : ((fun y : EuclideanHalfSpace 2 => y.val 1) '' Z).Countable)
    {x y : EuclideanHalfSpace 2} (hy : y ∈ connectedComponentIn Z x) : y.val 1 = x.val 1 := by
  have hx : x ∈ Z := by
    by_contra hx
    rw [connectedComponentIn_eq_empty hx] at hy
    exact hy
  have hf : Continuous fun y : EuclideanHalfSpace 2 => y.val 1 :=
    (EuclideanSpace.proj (1 : Fin 2)).continuous.comp continuous_subtype_val
  have hpre := (isPreconnected_connectedComponentIn (F := Z) (x := x)).image _ hf.continuousOn
  exact hZ.isTotallyDisconnected _ (image_mono (connectedComponentIn_subset Z x)) hpre
    (mem_image_of_mem _ hy) (mem_image_of_mem _ (mem_connectedComponentIn hx))

section PairSimpleEnds

variable {L : Type*} {Z : Set (EuclideanHalfSpace 2)} {X Y H : Fin 2 → ℝ → ℝ} {p q : Fin 2 → ℝ}
  (σ : Fin 2 → Bool → L)
  (h : IsTangleParam (𝓡∂ 2) Z (Fin.elim0 : Fin 0 → ℝ × ℝ → EuclideanHalfSpace 2 × ℝ)
    (fun j => ribbonBand (X j) (Y j) (H j) (p j) (q j)))

/-- The tangle of two ribbons has at most one end over each connected component of the end
locus, when its four end points have different second coordinates and the second coordinates of
the points of the end locus take countably many values. -/
theorem pairTangle_hasSimpleEnds
    (hZ : ((fun y : EuclideanHalfSpace 2 => y.val 1) '' Z).Countable)
    (hinj : Function.Injective fun e : Fin 2 × Bool => Y e.1 (bif e.2 then q e.1 else p e.1)) :
    (pairTangle σ h).HasSimpleEnds := by
  have : T2Space (EuclideanHalfSpace 2) :=
    inferInstanceAs (T2Space {x : EuclideanSpace ℝ (Fin 2) // 0 ≤ x 0})
  have hval : ∀ e : Fin 2 × Bool,
      (ribbonBand (X e.1) (Y e.1) (H e.1) (p e.1) (q e.1) (endParam e.2, 0)).1.val 1 =
        Y e.1 (bif e.2 then q e.1 else p e.1) := by
    rintro ⟨j, b⟩
    rw [ribbonBand_apply, curve_val_one]
    cases b
    · simp [endParam, param_zero]
    · simp [endParam, param_one]
  refine (StatedTangle.hasSimpleEnds_iff h (σ := σ) rfl).2 fun e e' hcc => hinj ?_
  have hmem : (ribbonBand (X e'.1) (Y e'.1) (H e'.1) (p e'.1) (q e'.1) (endParam e'.2, 0)).1 ∈
      connectedComponentIn Z
        (ribbonBand (X e.1) (Y e.1) (H e.1) (p e.1) (q e.1) (endParam e.2, 0)).1 := by
    rw [hcc]
    exact mem_connectedComponentIn
      (h.2.1 e'.1 (endParam e'.2) (endParam_mem e'.2) 0 ⟨by norm_num, by norm_num⟩).1
  have := val_one_eq_of_mem_connectedComponentIn hZ hmem
  rw [hval, hval] at this
  exact this.symm

end PairSimpleEnds

/-! ### The tilted coordinate ball -/

/-- The shear `(u, v, z) ↦ (u, v, z + v - u)` of `ℝ³`. -/
def tilt : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
  ContinuousLinearMap.id ℝ _ +
    (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3) - EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).smulRight
      (EuclideanSpace.single (2 : Fin 3) (1 : ℝ))

/-- The first coordinate of a sheared point. -/
theorem tilt_apply_zero (p : EuclideanSpace ℝ (Fin 3)) : tilt p 0 = p 0 := by
  simp [tilt]

/-- The second coordinate of a sheared point. -/
theorem tilt_apply_one (p : EuclideanSpace ℝ (Fin 3)) : tilt p 1 = p 1 := by
  simp [tilt]

/-- The third coordinate of a sheared point. -/
theorem tilt_apply_two (p : EuclideanSpace ℝ (Fin 3)) : tilt p 2 = p 2 + (p 1 - p 0) := by
  simp [tilt]

/-- The shear has determinant `1`. -/
theorem det_tilt : tilt.det = 1 := by
  rw [ContinuousLinearMap.det,
    ← LinearMap.det_toMatrix (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis, Matrix.det_fin_three]
  simp [LinearMap.toMatrix_apply, tilt_apply_zero, tilt_apply_one, tilt_apply_two]

/-- The shear is injective. -/
theorem injective_tilt : Function.Injective tilt := by
  intro p q h
  have h0 := congrArg (fun x : EuclideanSpace ℝ (Fin 3) => x 0) h
  have h1 := congrArg (fun x : EuclideanSpace ℝ (Fin 3) => x 1) h
  have h2 := congrArg (fun x : EuclideanSpace ℝ (Fin 3) => x 2) h
  simp only [tilt_apply_zero, tilt_apply_one, tilt_apply_two] at h0 h1 h2
  ext k
  fin_cases k
  · exact h0
  · exact h1
  · change p 2 = q 2
    linarith

/-- A tilted coordinate ball of the thickened half-plane: the point `(u, v, z)` of `ℝ³` goes to
the point over `(exp (u - v), u + v)` at the height `z + v - u`. -/
def tiltBall (p : EuclideanSpace ℝ (Fin 3)) : EuclideanHalfSpace 2 × ℝ :=
  (crossChart !₂[p 0, p 1], p 2 + (p 1 - p 0))

/-- The tilted coordinate ball is the coordinate ball `crossBall` after the shear. -/
theorem tiltBall_eq (p : EuclideanSpace ℝ (Fin 3)) : tiltBall p = crossBall (tilt p) := by
  rw [tiltBall, crossBall, tilt_apply_zero, tilt_apply_one, tilt_apply_two]

/-- The coordinate ball `crossBall` is injective. -/
theorem injective_crossBall : Function.Injective crossBall := by
  intro p q h
  have h1 := injective_crossChart (congrArg Prod.fst h)
  have h2 : p 2 = q 2 := congrArg Prod.snd h
  ext k
  fin_cases k
  · simpa using congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 0) h1
  · simpa using congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 1) h1
  · exact h2

/-- The map `tiltBall` parametrises an oriented coordinate ball of the thickened half-plane. -/
theorem isOrientedBall_tiltBall :
    IsOrientedBall (thickenedOrientation halfPlaneOrientation) tiltBall := by
  have he : tiltBall = fun p => crossBall (tilt p) := funext tiltBall_eq
  rw [he]
  obtain ⟨h1, h2, -⟩ := isOrientedBall_crossBall
  have ht : ContDiff ℝ ∞ (fun p : EuclideanSpace ℝ (Fin 3) => tilt p) := tilt.contDiff
  refine ⟨h1.comp ht.contMDiff, fun x => ?_,
    (injective_crossBall.comp injective_tilt).injOn⟩
  have hdet : 0 < (fderiv ℝ (fun p : EuclideanSpace ℝ (Fin 3) => tilt p) x).det := by
    rw [tilt.hasFDerivAt.fderiv, det_tilt]
    exact one_pos
  have h3 := Manifold.Orientation.preservesAt_ofModel_of_det_pos
    (_root_.Orientation.reindex ℝ (EuclideanSpace ℝ (Fin 3))
      (finCongr (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 3)).symm)
      (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.orientation) hdet
  exact Manifold.Orientation.PreservesAt.comp
    (f := fun p : EuclideanSpace ℝ (Fin 3) => tilt p) (g := crossBall) (x := x)
    (h2 (tilt x)) h3 (h1.mdifferentiableAt (by simp)) (ht.contMDiff.mdifferentiableAt (by simp))

/-- The tilted coordinate ball in the coordinates of the half-plane. -/
theorem tiltBall_apply (p : EuclideanSpace ℝ (Fin 3)) :
    tiltBall p = (pt (Real.exp (p 0 - p 1)) (p 0 + p 1), p 2 + (p 1 - p 0)) := by
  simp [tiltBall, crossChart]

/-- The first coordinate of a point of the tilted coordinate ball. -/
theorem tiltBall_val_zero (p : EuclideanSpace ℝ (Fin 3)) :
    (tiltBall p).1.val 0 = Real.exp (p 0 - p 1) := by
  rw [tiltBall_apply, pt_val_zero, max_eq_left (Real.exp_pos _).le]

/-- The second coordinate of a point of the tilted coordinate ball. -/
theorem tiltBall_val_one (p : EuclideanSpace ℝ (Fin 3)) :
    (tiltBall p).1.val 1 = p 0 + p 1 := by
  rw [tiltBall_apply, pt_val_one]

/-- The height of a point of the tilted coordinate ball. -/
theorem tiltBall_snd (p : EuclideanSpace ℝ (Fin 3)) : (tiltBall p).2 = p 2 + (p 1 - p 0) := rfl

/-- A point of the thickened half-plane over `(exp (u - v), u + v)` at the height `z` is the
image of the point `(u, v, z - (v - u))` of `ℝ³`. -/
theorem tiltBall_eq_of {x : EuclideanHalfSpace 2 × ℝ} {u v : ℝ}
    (h0 : x.1.val 0 = Real.exp (u - v)) (h1 : x.1.val 1 = u + v) :
    tiltBall !₂[u, v, x.2 - (v - u)] = x := by
  refine Prod.ext ?_ ?_
  · apply EuclideanHalfSpace.ext
    ext i
    fin_cases i
    · change (tiltBall !₂[u, v, x.2 - (v - u)]).1.val 0 = x.1.val 0
      rw [tiltBall_val_zero, h0]
      simp
    · change (tiltBall !₂[u, v, x.2 - (v - u)]).1.val 1 = x.1.val 1
      rw [tiltBall_val_one, h1]
      simp
  · rw [tiltBall_snd]
    simp

/-- A point of the thickened half-plane over `(exp (u - v), u + v)` at the height `z`, with
`|u| ≤ 3`, `|v| ≤ 3` and `|z - (v - u)| ≤ 3`, lies in the image of the standard ball. -/
theorem mem_image_tiltBall {x : EuclideanHalfSpace 2 × ℝ} {u v : ℝ} (hu : |u| ≤ 3)
    (hv : |v| ≤ 3) (hz : |x.2 - (v - u)| ≤ 3) (h0 : x.1.val 0 = Real.exp (u - v))
    (h1 : x.1.val 1 = u + v) : x ∈ tiltBall '' standardBall :=
  ⟨!₂[u, v, x.2 - (v - u)], mk_mem_standardBall hu hv hz, tiltBall_eq_of h0 h1⟩

/-! ### The crossing and its two smoothings -/

/-- One of the two coordinate functions `exp (-w) * cut p q w` and `smoothAbs w` has nonzero
derivative, when `p ≤ -7` and `7 ≤ q`. -/
theorem deriv_ne_zero_or {p q : ℝ} (hp : p ≤ -7) (hq : 7 ≤ q) (w : ℝ) :
    deriv (fun w => Real.exp (-w) * cut p q w) w ≠ 0 ∨ deriv smoothAbs w ≠ 0 := by
  by_cases h : -6 < w ∧ w < 6
  · left
    rw [deriv_exp_neg_mul_cut (by linarith [h.1]) (by linarith [h.2])]
    exact neg_ne_zero.2 (Real.exp_pos _).ne'
  · right
    rcases not_and_or.1 h with h | h
    · rw [deriv_smoothAbs_of_lt_neg (by linarith)]
      norm_num
    · rw [deriv_smoothAbs_of_lt (by linarith)]
      exact one_ne_zero

/-- A curve `w ↦ (exp (-w) * cut p q w, smoothAbs w)` with `p ≤ -7` and `7 ≤ q` passes twice
through a point only at parameters that differ by more than `1/2`. -/
theorem eq_or_lt_abs_sub {p q w w' : ℝ} (hp : p ≤ -7) (hq : 7 ≤ q)
    (e0 : Real.exp (-w) * cut p q w = Real.exp (-w') * cut p q w')
    (e1 : smoothAbs w = smoothAbs w') : w = w' ∨ 1 / 2 < |w - w'| := by
  have key : ∀ v v' : ℝ, smoothAbs v = smoothAbs v' → (v < p + 1 ∨ q - 1 < v) →
      v = v' ∨ 1 / 2 < |v - v'| := by
    intro v v' e1 hout
    have habs : 6 < |v| := by
      rcases hout with h | h
      · rw [abs_of_neg (by linarith)]
        linarith
      · rw [abs_of_pos (by linarith)]
        linarith
    have hs : smoothAbs v = |v| := smoothAbs_eq_abs_of_le (by linarith)
    have hv'abs : 3 / 2 ≤ |v'| := by
      have := smoothAbs_le v'
      rw [← e1, hs] at this
      linarith
    have hs' : smoothAbs v' = |v'| := smoothAbs_eq_abs_of_le hv'abs
    rw [hs, hs'] at e1
    rcases abs_eq_abs.1 e1 with h | h
    · exact Or.inl h
    · right
      have e : |v - v'| = 2 * |v| := by
        rw [show v - v' = 2 * v by linarith, abs_mul, abs_two]
      rw [e]
      linarith
  by_cases h : w < p + 1 ∨ q - 1 < w
  · exact key w w' e1 h
  · by_cases h' : w' < p + 1 ∨ q - 1 < w'
    · rcases key w' w e1.symm h' with h'' | h''
      · exact Or.inl h''.symm
      · right
        rwa [abs_sub_comm]
    · push Not at h h'
      rw [cut_eq_one h.1 h.2, cut_eq_one h'.1 h'.2, mul_one, mul_one] at e0
      have := Real.exp_injective e0
      left
      linarith

section Param

variable {r : ℝ} (h9 : 9 ≤ r) (h10 : 1 / 2 < |r - 10|) {Z : Set (EuclideanHalfSpace 2)}
  (hZ : pt 0 (-8) ∈ Z ∧ pt 0 r ∈ Z ∧ pt 0 (-10) ∈ Z ∧ pt 0 9 ∈ Z)

include h9 h10 hZ

/-- The two ribbons of the crossing form a boundary tangle: the ribbon over the graph
`x₀ = exp x₁ * cut (-8) r x₁` at the heights `hill x₁ - x₁`, and the ribbon over the graph
`x₀ = exp (-x₁) * cut (-10) 9 x₁` at the heights `-hill x₁ + x₁`.  For `r = 9` both ribbons end
over the boundary point `(0, 9)`, at the heights `-9` and `9`. -/
theorem isTangleParam_crossing :
    IsTangleParam (𝓡∂ 2) Z (Fin.elim0 : Fin 0 → ℝ × ℝ → EuclideanHalfSpace 2 × ℝ)
      (fun j => ribbonBand (![fun w => Real.exp w, fun w => Real.exp (-w)] j)
        (![fun w => w, fun w => w] j)
        (![fun w => hill w - w, fun w => -hill w + w] j)
        (![-8, -10] j) (![r, 9] j)) := by
  have hr1 : hill r = 0 := hill_of_ge (by linarith)
  refine isTangleParam_pair ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ _
  · rw [Fin.forall_fin_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    exact ⟨Real.contDiff_exp, Real.contDiff_exp.comp contDiff_neg⟩
  · rw [Fin.forall_fin_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    exact ⟨fun w => Real.exp_pos _, fun w => Real.exp_pos _⟩
  · rw [Fin.forall_fin_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    exact ⟨contDiff_id, contDiff_id⟩
  · rw [Fin.forall_fin_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    exact ⟨contDiff_hill.sub contDiff_id, contDiff_hill.neg.add contDiff_id⟩
  · rw [Fin.forall_fin_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    exact ⟨by linarith, by norm_num⟩
  · rw [Fin.forall_fin_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    exact ⟨fun w _ => Or.inr (by rw [deriv_id'']; exact one_ne_zero),
      fun w _ => Or.inr (by rw [deriv_id'']; exact one_ne_zero)⟩
  · rw [Fin.forall_fin_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    exact ⟨fun w _ w' _ _ e => Or.inl e, fun w _ w' _ _ e => Or.inl e⟩
  · simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    rintro w hw w' hw' e0 rfl
    rcases lt_trichotomy w 0 with hlt | rfl | hgt
    · exfalso
      rw [cut_eq_one (p := -10) (by linarith [hw.1]) (by linarith), mul_one] at e0
      have h1 : Real.exp w * cut (-8) r w ≤ Real.exp w :=
        mul_le_of_le_one_right (Real.exp_pos _).le (cut_le_one _ _ _)
      have h2 : Real.exp w < 1 := Real.exp_lt_one_iff.2 hlt
      have h3 : 1 < Real.exp (-w) := Real.one_lt_exp_iff.2 (by linarith)
      linarith
    · rw [hill_zero]
      norm_num
    · rcases le_or_gt w 8 with h8 | h8
      · exfalso
        rw [cut_eq_one (p := -8) (by linarith) (by linarith), mul_one] at e0
        have h1 : Real.exp (-w) * cut (-10) 9 w ≤ Real.exp (-w) :=
          mul_le_of_le_one_right (Real.exp_pos _).le (cut_le_one _ _ _)
        have h2 : Real.exp (-w) < 1 := Real.exp_lt_one_iff.2 (by linarith)
        have h3 : 1 < Real.exp w := Real.one_lt_exp_iff.2 hgt
        linarith
      · rw [hill_of_ge (by linarith), abs_of_neg (by linarith)]
        linarith
  · rw [Fin.forall_fin_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [hill_of_one_le (x := -8) (by norm_num), hr1, hill_of_one_le (x := -10) (by norm_num),
      hill_of_one_le (x := 9) (by norm_num)]
    constructor
    · rw [abs_of_pos (by linarith)]
      linarith
    · norm_num
  · simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    rintro w (rfl | rfl) w' (rfl | rfl)
    · rw [hill_of_one_le (x := -8) (by norm_num), hill_of_one_le (x := -10) (by norm_num)]
      norm_num
    · rw [hill_of_one_le (x := -8) (by norm_num), hill_of_one_le (x := 9) (by norm_num)]
      norm_num
    · rw [hr1, hill_of_one_le (x := -10) (by norm_num)]
      rw [show (0 - w - (-0 + -10) : ℝ) = -(w - 10) by ring, abs_neg]
      exact h10
    · rw [hr1, hill_of_one_le (x := 9) (by norm_num), abs_of_neg (by linarith)]
      linarith
  · rw [Fin.forall_fin_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    exact ⟨⟨hZ.1, hZ.2.1⟩, hZ.2.2.1, hZ.2.2.2⟩

/-- The two ribbons of the `0`-smoothing form a boundary tangle: the ribbon over the graph
`x₀ = exp (-smoothAbs x₁) * cut (-8) 9 x₁` at the heights `smoothAbs x₁`, and the ribbon over the
graph `x₀ = exp (smoothAbs x₁) * cut (-10) r x₁` at the heights `-smoothAbs x₁`. -/
theorem isTangleParam_zeroSmoothing :
    IsTangleParam (𝓡∂ 2) Z (Fin.elim0 : Fin 0 → ℝ × ℝ → EuclideanHalfSpace 2 × ℝ)
      (fun j => ribbonBand
        (![fun w => Real.exp (-smoothAbs w), fun w => Real.exp (smoothAbs w)] j)
        (![fun w => w, fun w => w] j) (![fun w => smoothAbs w, fun w => -smoothAbs w] j)
        (![-8, -10] j) (![9, r] j)) := by
  have key : ∀ w w' : ℝ, 1 / 2 < |smoothAbs w - -smoothAbs w'| := by
    intro w w'
    have h1 := one_le_smoothAbs w
    have h2 := one_le_smoothAbs w'
    rw [sub_neg_eq_add, abs_of_pos (by linarith)]
    linarith
  refine isTangleParam_pair ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ _
  · rw [Fin.forall_fin_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    exact ⟨Real.contDiff_exp.comp contDiff_smoothAbs.neg,
      Real.contDiff_exp.comp contDiff_smoothAbs⟩
  · rw [Fin.forall_fin_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    exact ⟨fun w => Real.exp_pos _, fun w => Real.exp_pos _⟩
  · rw [Fin.forall_fin_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    exact ⟨contDiff_id, contDiff_id⟩
  · rw [Fin.forall_fin_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    exact ⟨contDiff_smoothAbs, contDiff_smoothAbs.neg⟩
  · rw [Fin.forall_fin_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    exact ⟨by norm_num, by linarith⟩
  · rw [Fin.forall_fin_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    exact ⟨fun w _ => Or.inr (by rw [deriv_id'']; exact one_ne_zero),
      fun w _ => Or.inr (by rw [deriv_id'']; exact one_ne_zero)⟩
  · rw [Fin.forall_fin_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    exact ⟨fun w _ w' _ _ e => Or.inl e, fun w _ w' _ _ e => Or.inl e⟩
  · simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    exact fun w _ w' _ _ _ => key w w'
  · rw [Fin.forall_fin_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [smoothAbs_of_le_neg (w := -8) (by norm_num), smoothAbs_of_ge (w := 9) (by norm_num),
      smoothAbs_of_le_neg (w := -10) (by norm_num), smoothAbs_of_ge (w := r) (by linarith)]
    constructor
    · norm_num
    · rw [show (-(-(-10 : ℝ)) - -r) = r - 10 by ring]
      exact h10
  · simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    exact fun w _ w' _ => key w w'
  · rw [Fin.forall_fin_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    exact ⟨⟨hZ.1, hZ.2.2.2⟩, hZ.2.2.1, hZ.2.1⟩

/-- The two ribbons of the `∞`-smoothing form a boundary tangle: the ribbons over the curves
`w ↦ (exp (-w) * cut (-r) 9 w, smoothAbs w)` and `w ↦ (exp (-w) * cut (-10) 8 w, -smoothAbs w)`,
at the heights `w`.  For `r = 9` the first curve leaves the boundary point `(0, 9)` at the height
`-9` and comes back to it at the height `9`. -/
theorem isTangleParam_inftySmoothing :
    IsTangleParam (𝓡∂ 2) Z (Fin.elim0 : Fin 0 → ℝ × ℝ → EuclideanHalfSpace 2 × ℝ)
      (fun j => ribbonBand (![fun w => Real.exp (-w), fun w => Real.exp (-w)] j)
        (![fun w => smoothAbs w, fun w => -smoothAbs w] j) (![fun w => w, fun w => w] j)
        (![-r, -10] j) (![9, 8] j)) := by
  refine isTangleParam_pair ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ _
  · rw [Fin.forall_fin_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    exact ⟨Real.contDiff_exp.comp contDiff_neg, Real.contDiff_exp.comp contDiff_neg⟩
  · rw [Fin.forall_fin_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    exact ⟨fun w => Real.exp_pos _, fun w => Real.exp_pos _⟩
  · rw [Fin.forall_fin_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    exact ⟨contDiff_smoothAbs, contDiff_smoothAbs.neg⟩
  · rw [Fin.forall_fin_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    exact ⟨contDiff_id, contDiff_id⟩
  · rw [Fin.forall_fin_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    exact ⟨by linarith, by norm_num⟩
  · rw [Fin.forall_fin_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    refine ⟨fun w _ => deriv_ne_zero_or (by linarith) (by norm_num) w, fun w _ => ?_⟩
    rcases deriv_ne_zero_or (p := -10) (q := 8) (by norm_num) (by norm_num) w with h | h
    · exact Or.inl h
    · right
      have e : deriv (fun w => -smoothAbs w) w = -deriv smoothAbs w := deriv.neg
      rw [e]
      exact neg_ne_zero.2 h
  · rw [Fin.forall_fin_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    exact ⟨fun w _ w' _ e0 e1 => eq_or_lt_abs_sub (by linarith) (by norm_num) e0 e1,
      fun w _ w' _ e0 e1 =>
        eq_or_lt_abs_sub (by norm_num) (by norm_num) e0 (neg_injective e1)⟩
  · simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    intro w _ w' _ _ e1
    exfalso
    linarith [smoothAbs_pos w, smoothAbs_pos w']
  · rw [Fin.forall_fin_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    constructor
    · rw [abs_of_neg (by linarith)]
      linarith
    · norm_num
  · simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    rintro w (rfl | rfl) w' (rfl | rfl)
    · rw [show (-r - -10 : ℝ) = -(r - 10) by ring, abs_neg]
      exact h10
    · rw [abs_of_neg (by linarith)]
      linarith
    · norm_num
    · norm_num
  · rw [Fin.forall_fin_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [smoothAbs_of_le_neg (w := -r) (by linarith), smoothAbs_of_ge (w := 9) (by norm_num),
      smoothAbs_of_le_neg (w := -10) (by norm_num), smoothAbs_of_ge (w := 8) (by norm_num),
      neg_neg, neg_neg]
    exact ⟨⟨hZ.2.1, hZ.2.2.2⟩, hZ.2.2.1, hZ.1⟩

end Param

/-! ### The six ribbons -/

/-- The upper ribbon of the crossing: it stands over the graph `x₀ = exp x₁ * cut (-8) r x₁`,
`-8 ≤ x₁ ≤ r`, at the heights `hill x₁ - x₁`. -/
def strandOver (r : ℝ) : Set (EuclideanHalfSpace 2 × ℝ) :=
  ribbon (fun w => Real.exp w) (fun w => w) (fun w => hill w - w) (-8) r

/-- The lower ribbon of the crossing: it stands over the graph `x₀ = exp (-x₁) * cut (-10) 9 x₁`,
`-10 ≤ x₁ ≤ 9`, at the heights `-hill x₁ + x₁`. -/
def strandUnder : Set (EuclideanHalfSpace 2 × ℝ) :=
  ribbon (fun w => Real.exp (-w)) (fun w => w) (fun w => -hill w + w) (-10) 9

/-- The ribbon of the `0`-smoothing nearer to the boundary: it stands over the graph
`x₀ = exp (-smoothAbs x₁) * cut (-8) 9 x₁`, `-8 ≤ x₁ ≤ 9`, at the heights `smoothAbs x₁`. -/
def zeroLow : Set (EuclideanHalfSpace 2 × ℝ) :=
  ribbon (fun w => Real.exp (-smoothAbs w)) (fun w => w) (fun w => smoothAbs w) (-8) 9

/-- The ribbon of the `0`-smoothing farther from the boundary: it stands over the graph
`x₀ = exp (smoothAbs x₁) * cut (-10) r x₁`, `-10 ≤ x₁ ≤ r`, at the heights `-smoothAbs x₁`. -/
def zeroHigh (r : ℝ) : Set (EuclideanHalfSpace 2 × ℝ) :=
  ribbon (fun w => Real.exp (smoothAbs w)) (fun w => w) (fun w => -smoothAbs w) (-10) r

/-- The ribbon of the `∞`-smoothing on the side `x₁ > 0`: it stands over the curve
`w ↦ (exp (-w) * cut (-r) 9 w, smoothAbs w)`, `-r ≤ w ≤ 9`, at the heights `w`. -/
def inftyRight (r : ℝ) : Set (EuclideanHalfSpace 2 × ℝ) :=
  ribbon (fun w => Real.exp (-w)) (fun w => smoothAbs w) (fun w => w) (-r) 9

/-- The ribbon of the `∞`-smoothing on the side `x₁ < 0`: it stands over the curve
`w ↦ (exp (-w) * cut (-10) 8 w, -smoothAbs w)`, `-10 ≤ w ≤ 8`, at the heights `w`. -/
def inftyLeft : Set (EuclideanHalfSpace 2 × ℝ) :=
  ribbon (fun w => Real.exp (-w)) (fun w => -smoothAbs w) (fun w => w) (-10) 8

section Membership

variable {r : ℝ} {x : EuclideanHalfSpace 2 × ℝ}

/-- The points of the upper ribbon of the crossing. -/
theorem mem_strandOver : x ∈ strandOver r ↔ ∃ w ∈ Icc (-8 : ℝ) r,
    x.1.val 0 = Real.exp w * cut (-8) r w ∧ x.1.val 1 = w ∧ |x.2 - (hill w - w)| ≤ 1 / 4 :=
  Iff.rfl

/-- The points of the lower ribbon of the crossing. -/
theorem mem_strandUnder : x ∈ strandUnder ↔ ∃ w ∈ Icc (-10 : ℝ) 9,
    x.1.val 0 = Real.exp (-w) * cut (-10) 9 w ∧ x.1.val 1 = w ∧
      |x.2 - (-hill w + w)| ≤ 1 / 4 := Iff.rfl

/-- The points of the first ribbon of the `0`-smoothing. -/
theorem mem_zeroLow : x ∈ zeroLow ↔ ∃ w ∈ Icc (-8 : ℝ) 9,
    x.1.val 0 = Real.exp (-smoothAbs w) * cut (-8) 9 w ∧ x.1.val 1 = w ∧
      |x.2 - smoothAbs w| ≤ 1 / 4 := Iff.rfl

/-- The points of the second ribbon of the `0`-smoothing. -/
theorem mem_zeroHigh : x ∈ zeroHigh r ↔ ∃ w ∈ Icc (-10 : ℝ) r,
    x.1.val 0 = Real.exp (smoothAbs w) * cut (-10) r w ∧ x.1.val 1 = w ∧
      |x.2 - -smoothAbs w| ≤ 1 / 4 := Iff.rfl

/-- The points of the first ribbon of the `∞`-smoothing. -/
theorem mem_inftyRight : x ∈ inftyRight r ↔ ∃ w ∈ Icc (-r) 9,
    x.1.val 0 = Real.exp (-w) * cut (-r) 9 w ∧ x.1.val 1 = smoothAbs w ∧
      |x.2 - w| ≤ 1 / 4 := Iff.rfl

/-- The points of the second ribbon of the `∞`-smoothing. -/
theorem mem_inftyLeft : x ∈ inftyLeft ↔ ∃ w ∈ Icc (-10 : ℝ) 8,
    x.1.val 0 = Real.exp (-w) * cut (-10) 8 w ∧ x.1.val 1 = -smoothAbs w ∧
      |x.2 - w| ≤ 1 / 4 := Iff.rfl

end Membership

/-! ### The pictures in the tilted coordinate ball -/

section Pictures

variable {r : ℝ} {p : EuclideanSpace ℝ (Fin 3)}

/-- In the tilted coordinate ball the upper ribbon of the crossing is the ribbon over the first
coordinate axis at the height of the hill. -/
theorem tiltBall_mem_strandOver (h9 : 9 ≤ r) (hp : p ∈ standardBall) :
    tiltBall p ∈ strandOver r ↔ p 1 = 0 ∧ |p 2 - hill (p 0)| ≤ 1 / 4 := by
  have h0 := abs_le.1 (hp 0)
  have h1 := abs_le.1 (hp 1)
  rw [mem_strandOver]
  simp only [tiltBall_val_zero, tiltBall_val_one, tiltBall_snd]
  constructor
  · rintro ⟨w, -, e0, rfl, e2⟩
    rw [cut_eq_one (by linarith) (by linarith), mul_one] at e0
    have hp1 : p 1 = 0 := by linarith [Real.exp_injective e0]
    have e : p 2 + (p 1 - p 0) - (hill (p 0 + p 1) - (p 0 + p 1)) = p 2 - hill (p 0) := by
      rw [hp1, add_zero]
      ring
    rw [e] at e2
    exact ⟨hp1, e2⟩
  · rintro ⟨hp1, e2⟩
    refine ⟨p 0, ⟨by linarith, by linarith⟩, ?_, by rw [hp1, add_zero], ?_⟩
    · rw [cut_eq_one (by linarith) (by linarith), mul_one, hp1, sub_zero]
    · have e : p 2 + (p 1 - p 0) - (hill (p 0) - p 0) = p 2 - hill (p 0) := by
        rw [hp1]
        ring
      rw [e]
      exact e2

/-- In the tilted coordinate ball the lower ribbon of the crossing is the ribbon over the second
coordinate axis at the depth of the hill. -/
theorem tiltBall_mem_strandUnder (hp : p ∈ standardBall) :
    tiltBall p ∈ strandUnder ↔ p 0 = 0 ∧ |p 2 + hill (p 1)| ≤ 1 / 4 := by
  have h0 := abs_le.1 (hp 0)
  have h1 := abs_le.1 (hp 1)
  rw [mem_strandUnder]
  simp only [tiltBall_val_zero, tiltBall_val_one, tiltBall_snd]
  constructor
  · rintro ⟨w, -, e0, rfl, e2⟩
    rw [cut_eq_one (by linarith) (by linarith), mul_one] at e0
    have hp0 : p 0 = 0 := by linarith [Real.exp_injective e0]
    have e : p 2 + (p 1 - p 0) - (-hill (p 0 + p 1) + (p 0 + p 1)) = p 2 + hill (p 1) := by
      rw [hp0, zero_add]
      ring
    rw [e] at e2
    exact ⟨hp0, e2⟩
  · rintro ⟨hp0, e2⟩
    refine ⟨p 1, ⟨by linarith, by linarith⟩, ?_, by rw [hp0, zero_add], ?_⟩
    · rw [cut_eq_one (by linarith) (by linarith), mul_one, hp0, zero_sub]
    · have e : p 2 + (p 1 - p 0) - (-hill (p 1) + p 1) = p 2 + hill (p 1) := by
        rw [hp0]
        ring
      rw [e]
      exact e2

/-- In the tilted coordinate ball the first ribbon of the `0`-smoothing is the flat ribbon over
the arc `v - u = smoothAbs (u + v)`. -/
theorem tiltBall_mem_zeroLow (hp : p ∈ standardBall) :
    tiltBall p ∈ zeroLow ↔ |p 2| ≤ 1 / 4 ∧ p 1 - p 0 = smoothAbs (p 0 + p 1) := by
  have h0 := abs_le.1 (hp 0)
  have h1 := abs_le.1 (hp 1)
  rw [mem_zeroLow]
  simp only [tiltBall_val_zero, tiltBall_val_one, tiltBall_snd]
  constructor
  · rintro ⟨w, -, e0, rfl, e2⟩
    rw [cut_eq_one (by linarith) (by linarith), mul_one] at e0
    have e : p 1 - p 0 = smoothAbs (p 0 + p 1) := by linarith [Real.exp_injective e0]
    rw [← e, add_sub_cancel_right] at e2
    exact ⟨e2, e⟩
  · rintro ⟨e2, e⟩
    refine ⟨p 0 + p 1, ⟨by linarith, by linarith⟩, ?_, rfl, ?_⟩
    · rw [cut_eq_one (by linarith) (by linarith), mul_one, ← e]
      congr 1
      ring
    · rw [← e, add_sub_cancel_right]
      exact e2

/-- In the tilted coordinate ball the second ribbon of the `0`-smoothing is the flat ribbon over
the arc `v - u = -smoothAbs (u + v)`. -/
theorem tiltBall_mem_zeroHigh (h9 : 9 ≤ r) (hp : p ∈ standardBall) :
    tiltBall p ∈ zeroHigh r ↔ |p 2| ≤ 1 / 4 ∧ p 1 - p 0 = -smoothAbs (p 0 + p 1) := by
  have h0 := abs_le.1 (hp 0)
  have h1 := abs_le.1 (hp 1)
  rw [mem_zeroHigh]
  simp only [tiltBall_val_zero, tiltBall_val_one, tiltBall_snd]
  constructor
  · rintro ⟨w, -, e0, rfl, e2⟩
    rw [cut_eq_one (by linarith) (by linarith), mul_one] at e0
    have e : p 1 - p 0 = -smoothAbs (p 0 + p 1) := by linarith [Real.exp_injective e0]
    rw [← e, add_sub_cancel_right] at e2
    exact ⟨e2, e⟩
  · rintro ⟨e2, e⟩
    refine ⟨p 0 + p 1, ⟨by linarith, by linarith⟩, ?_, rfl, ?_⟩
    · rw [cut_eq_one (by linarith) (by linarith), mul_one]
      congr 1
      linarith
    · rw [← e, add_sub_cancel_right]
      exact e2

/-- In the tilted coordinate ball the first ribbon of the `∞`-smoothing is the flat ribbon over
the arc `u + v = smoothAbs (v - u)`. -/
theorem tiltBall_mem_inftyRight (h9 : 9 ≤ r) (hp : p ∈ standardBall) :
    tiltBall p ∈ inftyRight r ↔ |p 2| ≤ 1 / 4 ∧ p 0 + p 1 = smoothAbs (p 1 - p 0) := by
  have h0 := abs_le.1 (hp 0)
  have h1 := abs_le.1 (hp 1)
  rw [mem_inftyRight]
  simp only [tiltBall_val_zero, tiltBall_val_one, tiltBall_snd]
  constructor
  · rintro ⟨w, -, e0, e1, e2⟩
    have hw := abs_le.1 ((abs_le_smoothAbs w).trans_eq e1.symm)
    rw [cut_eq_one (by linarith) (by linarith), mul_one] at e0
    have hw' : w = p 1 - p 0 := by linarith [Real.exp_injective e0]
    rw [hw'] at e1 e2
    rw [add_sub_cancel_right] at e2
    exact ⟨e2, e1⟩
  · rintro ⟨e2, e⟩
    refine ⟨p 1 - p 0, ⟨by linarith, by linarith⟩, ?_, e, ?_⟩
    · rw [cut_eq_one (by linarith) (by linarith), mul_one]
      congr 1
      ring
    · rw [add_sub_cancel_right]
      exact e2

/-- In the tilted coordinate ball the second ribbon of the `∞`-smoothing is the flat ribbon over
the arc `u + v = -smoothAbs (v - u)`. -/
theorem tiltBall_mem_inftyLeft (hp : p ∈ standardBall) :
    tiltBall p ∈ inftyLeft ↔ |p 2| ≤ 1 / 4 ∧ p 0 + p 1 = -smoothAbs (p 1 - p 0) := by
  have h0 := abs_le.1 (hp 0)
  have h1 := abs_le.1 (hp 1)
  rw [mem_inftyLeft]
  simp only [tiltBall_val_zero, tiltBall_val_one, tiltBall_snd]
  constructor
  · rintro ⟨w, -, e0, e1, e2⟩
    have hs : smoothAbs w ≤ 6 := by linarith
    have hw := abs_le.1 ((abs_le_smoothAbs w).trans hs)
    rw [cut_eq_one (by linarith) (by linarith), mul_one] at e0
    have hw' : w = p 1 - p 0 := by linarith [Real.exp_injective e0]
    rw [hw'] at e1 e2
    rw [add_sub_cancel_right] at e2
    exact ⟨e2, e1⟩
  · rintro ⟨e2, e⟩
    refine ⟨p 1 - p 0, ⟨by linarith, by linarith⟩, ?_, e, ?_⟩
    · rw [cut_eq_one (by linarith) (by linarith), mul_one]
      congr 1
      ring
    · rw [add_sub_cancel_right]
      exact e2

end Pictures

/-! ### Outside the tilted coordinate ball -/

section Outside

variable {r : ℝ} {x : EuclideanHalfSpace 2 × ℝ}

/-- A point of the upper ribbon of the crossing lies in the coordinate ball, or on both
smoothings. -/
theorem strandOver_subset (h9 : 9 ≤ r) (hx : x ∈ strandOver r) :
    x ∈ tiltBall '' standardBall ∨
      (x ∈ zeroLow ∪ zeroHigh r ∧ x ∈ inftyRight r ∪ inftyLeft) := by
  obtain ⟨w, hw, h0, h1, h2⟩ := mem_strandOver.1 hx
  rcases le_or_gt w (-(3 / 2)) with hneg | hneg
  · right
    rw [hill_of_le_neg hneg, zero_sub] at h2
    refine ⟨Or.inl (mem_zeroLow.2 ⟨w, ⟨hw.1, by linarith⟩, ?_, h1, ?_⟩),
      Or.inr (mem_inftyLeft.2 ⟨-w, ⟨by linarith, by linarith [hw.1]⟩, ?_, ?_, ?_⟩)⟩
    · rw [h0, smoothAbs_of_le_neg hneg, neg_neg, cut_eq_left (q := 9) (by linarith),
        cut_eq_left (q := r) (by linarith)]
    · rw [smoothAbs_of_le_neg hneg]
      exact h2
    · rw [h0, neg_neg, cut_neg, neg_neg, cut_eq_left (q := 10) (by linarith),
        cut_eq_left (q := r) (by linarith)]
    · rw [h1, smoothAbs_neg, smoothAbs_of_le_neg hneg, neg_neg]
    · exact h2
  · rcases le_or_gt (3 / 2) w with hpos | hpos
    · right
      rw [hill_of_ge hpos, zero_sub] at h2
      refine ⟨Or.inr (mem_zeroHigh.2 ⟨w, ⟨by linarith, hw.2⟩, ?_, h1, ?_⟩),
        Or.inl (mem_inftyRight.2 ⟨-w, ⟨by linarith [hw.2], by linarith⟩, ?_, ?_, ?_⟩)⟩
      · rw [h0, smoothAbs_of_ge hpos, cut_eq_right (p := -10) (by linarith),
          cut_eq_right (p := -8) (by linarith)]
      · rw [smoothAbs_of_ge hpos]
        exact h2
      · rw [h0, neg_neg, cut_neg, neg_neg, cut_eq_right (p := -9) (by linarith),
          cut_eq_right (p := -8) (by linarith)]
      · rw [h1, smoothAbs_neg, smoothAbs_of_ge hpos]
      · exact h2
    · left
      have hh0 := hill_nonneg w
      have hh1 := hill_le_one w
      have h2' := abs_le.1 h2
      refine mem_image_tiltBall (u := w) (v := 0) (abs_le.2 ⟨by linarith, by linarith⟩)
        (by norm_num) (abs_le.2 ⟨by linarith, by linarith⟩) ?_ (by rw [h1, add_zero])
      rw [h0, cut_eq_one (by linarith) (by linarith), mul_one, sub_zero]

/-- A point of the lower ribbon of the crossing lies in the coordinate ball, or on both
smoothings. -/
theorem strandUnder_subset (h9 : 9 ≤ r) (hx : x ∈ strandUnder) :
    x ∈ tiltBall '' standardBall ∨
      (x ∈ zeroLow ∪ zeroHigh r ∧ x ∈ inftyRight r ∪ inftyLeft) := by
  obtain ⟨w, hw, h0, h1, h2⟩ := mem_strandUnder.1 hx
  rcases le_or_gt w (-(3 / 2)) with hneg | hneg
  · right
    rw [hill_of_le_neg hneg, neg_zero, zero_add] at h2
    refine ⟨Or.inr (mem_zeroHigh.2 ⟨w, ⟨hw.1, by linarith⟩, ?_, h1, ?_⟩),
      Or.inr (mem_inftyLeft.2 ⟨w, ⟨hw.1, by linarith⟩, ?_, ?_, h2⟩)⟩
    · rw [h0, smoothAbs_of_le_neg hneg, cut_eq_left (q := r) (by linarith),
        cut_eq_left (q := 9) (by linarith)]
    · rw [smoothAbs_of_le_neg hneg, neg_neg]
      exact h2
    · rw [h0, cut_eq_left (q := 8) (by linarith), cut_eq_left (q := 9) (by linarith)]
    · rw [h1, smoothAbs_of_le_neg hneg, neg_neg]
  · rcases le_or_gt (3 / 2) w with hpos | hpos
    · right
      rw [hill_of_ge hpos, neg_zero, zero_add] at h2
      refine ⟨Or.inl (mem_zeroLow.2 ⟨w, ⟨by linarith, hw.2⟩, ?_, h1, ?_⟩),
        Or.inl (mem_inftyRight.2 ⟨w, ⟨by linarith, hw.2⟩, ?_, ?_, h2⟩)⟩
      · rw [h0, smoothAbs_of_ge hpos, cut_eq_right (p := -8) (by linarith),
          cut_eq_right (p := -10) (by linarith)]
      · rw [smoothAbs_of_ge hpos]
        exact h2
      · rw [h0, cut_eq_right (p := -r) (by linarith), cut_eq_right (p := -10) (by linarith)]
      · rw [h1, smoothAbs_of_ge hpos]
    · left
      have hh0 := hill_nonneg w
      have hh1 := hill_le_one w
      have h2' := abs_le.1 h2
      refine mem_image_tiltBall (u := 0) (v := w) (by norm_num)
        (abs_le.2 ⟨by linarith, by linarith⟩) (abs_le.2 ⟨by linarith, by linarith⟩) ?_
        (by rw [h1, zero_add])
      rw [h0, cut_eq_one (by linarith) (by linarith), mul_one, zero_sub]

/-- A point of the first ribbon of the `0`-smoothing lies in the coordinate ball or on the
crossing. -/
theorem zeroLow_subset (h9 : 9 ≤ r) (hx : x ∈ zeroLow) :
    x ∈ tiltBall '' standardBall ∨ x ∈ strandOver r ∪ strandUnder := by
  obtain ⟨w, hw, h0, h1, h2⟩ := mem_zeroLow.1 hx
  rcases le_or_gt w (-(3 / 2)) with hneg | hneg
  · right
    rw [smoothAbs_of_le_neg hneg] at h2
    refine Or.inl (mem_strandOver.2 ⟨w, ⟨hw.1, by linarith⟩, ?_, h1, ?_⟩)
    · rw [h0, smoothAbs_of_le_neg hneg, neg_neg, cut_eq_left (q := 9) (by linarith),
        cut_eq_left (q := r) (by linarith)]
    · rw [hill_of_le_neg hneg, zero_sub]
      exact h2
  · rcases le_or_gt (3 / 2) w with hpos | hpos
    · right
      rw [smoothAbs_of_ge hpos] at h2
      refine Or.inr (mem_strandUnder.2 ⟨w, ⟨by linarith, hw.2⟩, ?_, h1, ?_⟩)
      · rw [h0, smoothAbs_of_ge hpos, cut_eq_right (p := -8) (by linarith),
          cut_eq_right (p := -10) (by linarith)]
      · rw [hill_of_ge hpos, neg_zero, zero_add]
        exact h2
    · left
      have hs0 := smoothAbs_pos w
      have hs1 := smoothAbs_le w
      have habs : |w| < 3 / 2 := abs_lt.2 ⟨hneg, hpos⟩
      have e : x.2 - ((w + smoothAbs w) / 2 - (w - smoothAbs w) / 2) = x.2 - smoothAbs w := by
        ring
      refine mem_image_tiltBall (u := (w - smoothAbs w) / 2) (v := (w + smoothAbs w) / 2)
        (abs_le.2 ⟨by linarith, by linarith⟩) (abs_le.2 ⟨by linarith, by linarith⟩)
        (by rw [e]; exact h2.trans (by norm_num)) ?_ (by rw [h1]; ring)
      rw [h0, cut_eq_one (by linarith) (by linarith), mul_one]
      congr 1
      ring

/-- A point of the second ribbon of the `0`-smoothing lies in the coordinate ball or on the
crossing. -/
theorem zeroHigh_subset (h9 : 9 ≤ r) (hx : x ∈ zeroHigh r) :
    x ∈ tiltBall '' standardBall ∨ x ∈ strandOver r ∪ strandUnder := by
  obtain ⟨w, hw, h0, h1, h2⟩ := mem_zeroHigh.1 hx
  rcases le_or_gt w (-(3 / 2)) with hneg | hneg
  · right
    rw [smoothAbs_of_le_neg hneg, neg_neg] at h2
    refine Or.inr (mem_strandUnder.2 ⟨w, ⟨hw.1, by linarith⟩, ?_, h1, ?_⟩)
    · rw [h0, smoothAbs_of_le_neg hneg, cut_eq_left (q := r) (by linarith),
        cut_eq_left (q := 9) (by linarith)]
    · rw [hill_of_le_neg hneg, neg_zero, zero_add]
      exact h2
  · rcases le_or_gt (3 / 2) w with hpos | hpos
    · right
      rw [smoothAbs_of_ge hpos] at h2
      refine Or.inl (mem_strandOver.2 ⟨w, ⟨by linarith, hw.2⟩, ?_, h1, ?_⟩)
      · rw [h0, smoothAbs_of_ge hpos, cut_eq_right (p := -10) (by linarith),
          cut_eq_right (p := -8) (by linarith)]
      · rw [hill_of_ge hpos, zero_sub]
        exact h2
    · left
      have hs0 := smoothAbs_pos w
      have hs1 := smoothAbs_le w
      have habs : |w| < 3 / 2 := abs_lt.2 ⟨hneg, hpos⟩
      have e : x.2 - ((w - smoothAbs w) / 2 - (w + smoothAbs w) / 2) = x.2 - -smoothAbs w := by
        ring
      refine mem_image_tiltBall (u := (w + smoothAbs w) / 2) (v := (w - smoothAbs w) / 2)
        (abs_le.2 ⟨by linarith, by linarith⟩) (abs_le.2 ⟨by linarith, by linarith⟩)
        (by rw [e]; exact h2.trans (by norm_num)) ?_ (by rw [h1]; ring)
      rw [h0, cut_eq_one (by linarith) (by linarith), mul_one]
      congr 1
      ring

/-- A point of the first ribbon of the `∞`-smoothing lies in the coordinate ball or on the
crossing. -/
theorem inftyRight_subset (h9 : 9 ≤ r) (hx : x ∈ inftyRight r) :
    x ∈ tiltBall '' standardBall ∨ x ∈ strandOver r ∪ strandUnder := by
  obtain ⟨w, hw, h0, h1, h2⟩ := mem_inftyRight.1 hx
  rcases le_or_gt w (-(3 / 2)) with hneg | hneg
  · right
    refine Or.inl (mem_strandOver.2 ⟨-w, ⟨by linarith, by linarith [hw.1]⟩, ?_, ?_, ?_⟩)
    · rw [h0, cut_neg (-8) r w, neg_neg, cut_eq_left (q := 9) (by linarith),
        cut_eq_left (q := 8) (by linarith)]
    · rw [h1, smoothAbs_of_le_neg hneg]
    · rw [hill_neg, hill_of_le_neg hneg, zero_sub, neg_neg]
      exact h2
  · rcases le_or_gt (3 / 2) w with hpos | hpos
    · right
      refine Or.inr (mem_strandUnder.2 ⟨w, ⟨by linarith, hw.2⟩, ?_, ?_, ?_⟩)
      · rw [h0, cut_eq_right (p := -r) (by linarith), cut_eq_right (p := -10) (by linarith)]
      · rw [h1, smoothAbs_of_ge hpos]
      · rw [hill_of_ge hpos, neg_zero, zero_add]
        exact h2
    · left
      have hs0 := smoothAbs_pos w
      have hs1 := smoothAbs_le w
      have habs : |w| < 3 / 2 := abs_lt.2 ⟨hneg, hpos⟩
      have e : x.2 - ((smoothAbs w + w) / 2 - (smoothAbs w - w) / 2) = x.2 - w := by ring
      refine mem_image_tiltBall (u := (smoothAbs w - w) / 2) (v := (smoothAbs w + w) / 2)
        (abs_le.2 ⟨by linarith, by linarith⟩) (abs_le.2 ⟨by linarith, by linarith⟩)
        (by rw [e]; exact h2.trans (by norm_num)) ?_ (by rw [h1]; ring)
      rw [h0, cut_eq_one (by linarith) (by linarith), mul_one]
      congr 1
      ring

/-- A point of the second ribbon of the `∞`-smoothing lies in the coordinate ball or on the
crossing. -/
theorem inftyLeft_subset (h9 : 9 ≤ r) (hx : x ∈ inftyLeft) :
    x ∈ tiltBall '' standardBall ∨ x ∈ strandOver r ∪ strandUnder := by
  obtain ⟨w, hw, h0, h1, h2⟩ := mem_inftyLeft.1 hx
  rcases le_or_gt w (-(3 / 2)) with hneg | hneg
  · right
    refine Or.inr (mem_strandUnder.2 ⟨w, ⟨hw.1, by linarith⟩, ?_, ?_, ?_⟩)
    · rw [h0, cut_eq_left (q := 8) (by linarith), cut_eq_left (q := 9) (by linarith)]
    · rw [h1, smoothAbs_of_le_neg hneg, neg_neg]
    · rw [hill_of_le_neg hneg, neg_zero, zero_add]
      exact h2
  · rcases le_or_gt (3 / 2) w with hpos | hpos
    · right
      refine Or.inl (mem_strandOver.2 ⟨-w, ⟨by linarith [hw.2], by linarith⟩, ?_, ?_, ?_⟩)
      · rw [h0, cut_neg (-8) r w, neg_neg, cut_eq_right (p := -10) (by linarith),
          cut_eq_right (p := -r) (by linarith)]
      · rw [h1, smoothAbs_of_ge hpos]
      · rw [hill_neg, hill_of_ge hpos, zero_sub, neg_neg]
        exact h2
    · left
      have hs0 := smoothAbs_pos w
      have hs1 := smoothAbs_le w
      have habs : |w| < 3 / 2 := abs_lt.2 ⟨hneg, hpos⟩
      have e : x.2 - ((-smoothAbs w + w) / 2 - (-smoothAbs w - w) / 2) = x.2 - w := by ring
      refine mem_image_tiltBall (u := (-smoothAbs w - w) / 2) (v := (-smoothAbs w + w) / 2)
        (abs_le.2 ⟨by linarith, by linarith⟩) (abs_le.2 ⟨by linarith, by linarith⟩)
        (by rw [e]; exact h2.trans (by norm_num)) ?_ (by rw [h1]; ring)
      rw [h0, cut_eq_one (by linarith) (by linarith), mul_one]
      congr 1
      ring

end Outside

/-! ### The skein triple -/

/-- If the points of the tilted coordinate ball lying on `T` are those of the picture `P`, then
`T` meets the image of the standard ball in the image of `P`. -/
theorem inter_image_tiltBall {T : Set (EuclideanHalfSpace 2 × ℝ)}
    {P : Set (EuclideanSpace ℝ (Fin 3))}
    (h : ∀ p ∈ standardBall, tiltBall p ∈ T ↔ p ∈ P) :
    T ∩ tiltBall '' standardBall = tiltBall '' (P ∩ standardBall) := by
  ext x
  constructor
  · rintro ⟨hx, p, hp, rfl⟩
    exact ⟨p, ⟨(h p hp).1 hx, hp⟩, rfl⟩
  · rintro ⟨p, ⟨hpP, hp⟩, rfl⟩
    exact ⟨(h p hp).2 hpP, p, hp, rfl⟩

section Triple

variable {L : Type*} {Z : Set (EuclideanHalfSpace 2)} {r : ℝ} (h9 : 9 ≤ r)
  (h10 : 1 / 2 < |r - 10|) (hZ : pt 0 (-8) ∈ Z ∧ pt 0 r ∈ Z ∧ pt 0 (-10) ∈ Z ∧ pt 0 9 ∈ Z)
  (a₁ b₁ a₂ b₂ : L)

/-- The crossing: the stated tangle of the two ribbons `strandOver r` and `strandUnder`.  Its
four ends lie over the boundary points `(0, -8)`, `(0, r)`, `(0, -10)`, `(0, 9)`, at the heights
`8`, `-r`, `-10`, `9`, and carry the labels `a₁`, `b₁`, `a₂`, `b₂`.  For `r = 9` the second and
the fourth end lie over the same boundary point. -/
def crossingTangle : StatedTangle (𝓡∂ 2) Z L :=
  pairTangle ![fun b => bif b then b₁ else a₁, fun b => bif b then b₂ else a₂]
    (isTangleParam_crossing h9 h10 hZ)

/-- The `0`-smoothing of the crossing: the stated tangle of the two ribbons `zeroLow` and
`zeroHigh r`, with the same ends and labels as the crossing. -/
def zeroTangle : StatedTangle (𝓡∂ 2) Z L :=
  pairTangle ![fun b => bif b then b₂ else a₁, fun b => bif b then b₁ else a₂]
    (isTangleParam_zeroSmoothing h9 h10 hZ)

/-- The `∞`-smoothing of the crossing: the stated tangle of the two ribbons `inftyRight r` and
`inftyLeft`, with the same ends and labels as the crossing. -/
def inftyTangle : StatedTangle (𝓡∂ 2) Z L :=
  pairTangle ![fun b => bif b then b₂ else b₁, fun b => bif b then a₁ else a₂]
    (isTangleParam_inftySmoothing h9 h10 hZ)

/-- The set of points of the crossing is the union of its two ribbons. -/
theorem crossingTangle_fst :
    (crossingTangle h9 h10 hZ a₁ b₁ a₂ b₂).1.1 = strandOver r ∪ strandUnder := by
  refine pairTangle_fst _ _
    (Fin.forall_fin_two.2 ⟨fun w => (Real.exp_pos _).le, fun w => (Real.exp_pos _).le⟩) ?_
  rw [Fin.forall_fin_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  exact ⟨by linarith, by norm_num⟩

/-- The set of points of the `0`-smoothing is the union of its two ribbons. -/
theorem zeroTangle_fst :
    (zeroTangle h9 h10 hZ a₁ b₁ a₂ b₂).1.1 = zeroLow ∪ zeroHigh r := by
  refine pairTangle_fst _ _
    (Fin.forall_fin_two.2 ⟨fun w => (Real.exp_pos _).le, fun w => (Real.exp_pos _).le⟩) ?_
  rw [Fin.forall_fin_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  exact ⟨by norm_num, by linarith⟩

/-- The set of points of the `∞`-smoothing is the union of its two ribbons. -/
theorem inftyTangle_fst :
    (inftyTangle h9 h10 hZ a₁ b₁ a₂ b₂).1.1 = inftyRight r ∪ inftyLeft := by
  refine pairTangle_fst _ _
    (Fin.forall_fin_two.2 ⟨fun w => (Real.exp_pos _).le, fun w => (Real.exp_pos _).le⟩) ?_
  rw [Fin.forall_fin_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  exact ⟨by linarith, by norm_num⟩

/-- The ends with the label `l` of the crossing and of its two smoothings: the end segments over
the boundary points `(0, -8)`, `(0, r)`, `(0, -10)`, `(0, 9)` at the heights `8`, `-r`, `-10`,
`9`, with the labels `a₁`, `b₁`, `a₂`, `b₂`. -/
def tripleEnds (r : ℝ) (a₁ b₁ a₂ b₂ l : L) : Set (EuclideanHalfSpace 2 × ℝ) :=
  {x | (a₁ = l ∧ x ∈ endSeg (-8) 8) ∨ (b₁ = l ∧ x ∈ endSeg r (-r)) ∨
    (a₂ = l ∧ x ∈ endSeg (-10) (-10)) ∨ (b₂ = l ∧ x ∈ endSeg 9 9)}

/-- The ends of the crossing. -/
theorem crossingTangle_snd :
    (crossingTangle h9 h10 hZ a₁ b₁ a₂ b₂).1.2 = tripleEnds r a₁ b₁ a₂ b₂ := by
  funext l
  ext x
  rw [crossingTangle, mem_pairTangle_snd]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, cond_false, cond_true]
  rw [hill_of_one_le (x := -8) (by norm_num), hill_of_ge (w := r) (by linarith),
    hill_of_one_le (x := -10) (by norm_num), hill_of_one_le (x := 9) (by norm_num),
    zero_sub, zero_sub, neg_neg, neg_zero, zero_add, zero_add]
  rfl

/-- The `0`-smoothing has the ends of the crossing, with the same labels. -/
theorem zeroTangle_snd :
    (zeroTangle h9 h10 hZ a₁ b₁ a₂ b₂).1.2 = tripleEnds r a₁ b₁ a₂ b₂ := by
  have hs8 : smoothAbs (-8) = 8 := by
    rw [smoothAbs_of_le_neg (by norm_num)]
    norm_num
  have hs10 : smoothAbs (-10) = 10 := by
    rw [smoothAbs_of_le_neg (by norm_num)]
    norm_num
  funext l
  ext x
  rw [zeroTangle, mem_pairTangle_snd]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, cond_false, cond_true]
  rw [hs8, hs10, smoothAbs_of_ge (w := 9) (by norm_num), smoothAbs_of_ge (w := r) (by linarith)]
  change _ ↔ (a₁ = l ∧ x ∈ endSeg (-8) 8) ∨ (b₁ = l ∧ x ∈ endSeg r (-r)) ∨
    (a₂ = l ∧ x ∈ endSeg (-10) (-10)) ∨ (b₂ = l ∧ x ∈ endSeg 9 9)
  tauto

/-- The `∞`-smoothing has the ends of the crossing, with the same labels. -/
theorem inftyTangle_snd :
    (inftyTangle h9 h10 hZ a₁ b₁ a₂ b₂).1.2 = tripleEnds r a₁ b₁ a₂ b₂ := by
  have hs8 : smoothAbs 8 = 8 := smoothAbs_of_ge (by norm_num)
  have hs10 : smoothAbs (-10) = 10 := by
    rw [smoothAbs_of_le_neg (by norm_num)]
    norm_num
  have hsr : smoothAbs (-r) = r := by
    rw [smoothAbs_of_le_neg (by linarith), neg_neg]
  funext l
  ext x
  rw [inftyTangle, mem_pairTangle_snd]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, cond_false, cond_true]
  rw [hs8, hs10, hsr, smoothAbs_of_ge (w := 9) (by norm_num)]
  change _ ↔ (a₁ = l ∧ x ∈ endSeg (-8) 8) ∨ (b₁ = l ∧ x ∈ endSeg r (-r)) ∨
    (a₂ = l ∧ x ∈ endSeg (-10) (-10)) ∨ (b₂ = l ∧ x ∈ endSeg 9 9)
  tauto

/-- **A skein triple of stated boundary tangles next to a boundary point.**  In the thickened
half-plane, the crossing of the two ribbons over the graphs `x₀ = exp x₁` and `x₀ = exp (-x₁)`
(cut off so as to end on the boundary line) and its two smoothings form a skein triple, for the
standard orientation of the half-plane, for every end locus containing the end points and for
all labels of the four ends.  For `r = 9` two of the four ends lie over the boundary point
`(0, 9)`, and the crossing lies next to them. -/
theorem isSkeinTriple_crossingTangle :
    (crossingTangle h9 h10 hZ a₁ b₁ a₂ b₂).IsSkeinTriple halfPlaneOrientation
      (zeroTangle h9 h10 hZ a₁ b₁ a₂ b₂) (inftyTangle h9 h10 hZ a₁ b₁ a₂ b₂) := by
  have hr8 : 0 < r + 8 := by linarith
  refine ⟨tiltBall, isOrientedBall_tiltBall,
    ⟨0, 2, _, _, isTangleParam_crossing h9 h10 hZ, rfl, Or.inr ?_, Or.inr ?_⟩,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · refine ⟨0, 8 / (r + 8), 1 / (r + 8), 1, by positivity, by norm_num, fun t ht s hs => ?_⟩
    have hpar : param (-8) r (8 / (r + 8) + 1 / (r + 8) * t) = t := by
      unfold param
      field_simp
      ring
    have e1 : 8 / (r + 8) + 1 / (r + 8) * t = (8 + t) / (r + 8) := by ring
    refine ⟨?_, ?_, ?_⟩
    · rw [e1]
      exact div_nonneg (by linarith [ht.1]) hr8.le
    · rw [e1, div_le_one hr8]
      linarith [ht.2]
    · simp only [Matrix.cons_val_zero]
      rw [ribbonBand_apply, curve, hpar, tiltBall_apply,
        cut_eq_one (by linarith [ht.1]) (by linarith [ht.2]), mul_one]
      simp only [one_mul, overRibbon, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val, sub_zero, add_zero, Prod.mk.injEq, true_and]
      ring
  · refine ⟨1, 10 / 19, 1 / 19, 1, by norm_num, by norm_num, fun t ht s hs =>
      ⟨by linarith [ht.1], by linarith [ht.2], ?_⟩⟩
    have hpar : param (-10) 9 (10 / 19 + 1 / 19 * t) = t := by
      unfold param
      ring
    simp only [Matrix.cons_val_one, Matrix.cons_val_zero]
    rw [ribbonBand_apply, curve, hpar, tiltBall_apply,
      cut_eq_one (by linarith [ht.1]) (by linarith [ht.2]), mul_one]
    simp only [one_mul, underRibbon, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val, zero_sub, zero_add, Prod.mk.injEq, true_and]
    ring
  · rw [crossingTangle_fst]
    refine inter_image_tiltBall fun p hp => ?_
    rw [mem_union, tiltBall_mem_strandOver h9 hp, tiltBall_mem_strandUnder hp]
    rfl
  · rw [zeroTangle_fst]
    refine inter_image_tiltBall fun p hp => ?_
    rw [mem_union, tiltBall_mem_zeroLow hp, tiltBall_mem_zeroHigh h9 hp]
    change _ ↔ |p 2| ≤ 1 / 4 ∧ |p 1 - p 0| = smoothAbs (p 0 + p 1)
    rw [abs_eq (smoothAbs_pos _).le]
    tauto
  · rw [inftyTangle_fst]
    refine inter_image_tiltBall fun p hp => ?_
    rw [mem_union, tiltBall_mem_inftyRight h9 hp, tiltBall_mem_inftyLeft hp]
    change _ ↔ |p 2| ≤ 1 / 4 ∧ |p 0 + p 1| = smoothAbs (p 1 - p 0)
    rw [abs_eq (smoothAbs_pos _).le]
    tauto
  · rw [crossingTangle_fst, zeroTangle_fst]
    ext x
    constructor
    · rintro ⟨hx | hx, hxB⟩
      · exact ⟨((strandOver_subset h9 hx).resolve_left hxB).1, hxB⟩
      · exact ⟨((strandUnder_subset h9 hx).resolve_left hxB).1, hxB⟩
    · rintro ⟨hx | hx, hxB⟩
      · exact ⟨(zeroLow_subset h9 hx).resolve_left hxB, hxB⟩
      · exact ⟨(zeroHigh_subset h9 hx).resolve_left hxB, hxB⟩
  · rw [crossingTangle_fst, inftyTangle_fst]
    ext x
    constructor
    · rintro ⟨hx | hx, hxB⟩
      · exact ⟨((strandOver_subset h9 hx).resolve_left hxB).2, hxB⟩
      · exact ⟨((strandUnder_subset h9 hx).resolve_left hxB).2, hxB⟩
    · rintro ⟨hx | hx, hxB⟩
      · exact ⟨(inftyRight_subset h9 hx).resolve_left hxB, hxB⟩
      · exact ⟨(inftyLeft_subset h9 hx).resolve_left hxB, hxB⟩
  · rw [crossingTangle_snd, zeroTangle_snd]
  · rw [crossingTangle_snd, inftyTangle_snd]

section Coordinates

variable {x : EuclideanHalfSpace 2 × ℝ} {u v : ℝ} (hu : |u| ≤ 3) (hv : |v| ≤ 3)
  (hz : |x.2 - (v - u)| ≤ 3) (h0 : x.1.val 0 = Real.exp (u - v)) (h1 : x.1.val 1 = u + v)

include hu hv hz h0 h1

/-- The crossing in the coordinates `(u, v)` of the half-plane, in which a point is
`(exp (u - v), u + v)`, the heights being counted from `v - u`: for `|u| ≤ 3`, `|v| ≤ 3` and
heights within `3` of `v - u`, it consists of the ribbon over the axis `v = 0` at the height
`hill u` and of the ribbon over the axis `u = 0` at the height `-hill v`. -/
theorem mem_crossingTangle_iff :
    x ∈ (crossingTangle h9 h10 hZ a₁ b₁ a₂ b₂).1.1 ↔
      (v = 0 ∧ |x.2 - (v - u) - hill u| ≤ 1 / 4) ∨
        (u = 0 ∧ |x.2 - (v - u) + hill v| ≤ 1 / 4) := by
  have hp := mk_mem_standardBall hu hv hz
  conv_lhs => rw [← tiltBall_eq_of h0 h1]
  rw [crossingTangle_fst, mem_union, tiltBall_mem_strandOver h9 hp, tiltBall_mem_strandUnder hp]
  simp

/-- The `0`-smoothing in the coordinates `(u, v)` of the half-plane, the heights being counted
from `v - u`: it consists of the flat ribbons over the two arcs `|v - u| = smoothAbs (u + v)`. -/
theorem mem_zeroTangle_iff :
    x ∈ (zeroTangle h9 h10 hZ a₁ b₁ a₂ b₂).1.1 ↔
      |x.2 - (v - u)| ≤ 1 / 4 ∧ |v - u| = smoothAbs (u + v) := by
  have hp := mk_mem_standardBall hu hv hz
  conv_lhs => rw [← tiltBall_eq_of h0 h1]
  rw [zeroTangle_fst, mem_union, tiltBall_mem_zeroLow hp, tiltBall_mem_zeroHigh h9 hp,
    abs_eq (smoothAbs_pos _).le]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  tauto

/-- The `∞`-smoothing in the coordinates `(u, v)` of the half-plane, the heights being counted
from `v - u`: it consists of the flat ribbons over the two arcs `|u + v| = smoothAbs (v - u)`. -/
theorem mem_inftyTangle_iff :
    x ∈ (inftyTangle h9 h10 hZ a₁ b₁ a₂ b₂).1.1 ↔
      |x.2 - (v - u)| ≤ 1 / 4 ∧ |u + v| = smoothAbs (v - u) := by
  have hp := mk_mem_standardBall hu hv hz
  conv_lhs => rw [← tiltBall_eq_of h0 h1]
  rw [inftyTangle_fst, mem_union, tiltBall_mem_inftyRight h9 hp, tiltBall_mem_inftyLeft hp,
    abs_eq (smoothAbs_pos _).le]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  tauto

end Coordinates

end Triple

/-! ### The ends of the crossing for `r > 9` -/

section SimpleEnds

variable {L : Type*} {Z : Set (EuclideanHalfSpace 2)} {r : ℝ} (h9 : 9 ≤ r)
  (h10 : 1 / 2 < |r - 10|) (hZ : pt 0 (-8) ∈ Z ∧ pt 0 r ∈ Z ∧ pt 0 (-10) ∈ Z ∧ pt 0 9 ∈ Z)
  (a₁ b₁ a₂ b₂ : L) (hr : 9 < r)
  (hZc : ((fun y : EuclideanHalfSpace 2 => y.val 1) '' Z).Countable)

include hr hZc

/-- For `r > 9` the crossing has at most one end over each connected component of the end locus,
when the second coordinates of the points of the end locus take countably many values: for
instance when the end locus consists of the four end points. -/
theorem crossingTangle_hasSimpleEnds :
    (crossingTangle h9 h10 hZ a₁ b₁ a₂ b₂).HasSimpleEnds := by
  refine pairTangle_hasSimpleEnds _ _ hZc ?_
  rintro ⟨j, b⟩ ⟨j', b'⟩ e
  fin_cases j <;> fin_cases j' <;> cases b <;> cases b' <;>
    first | rfl | (norm_num at e; done) | (norm_num at e; linarith)

/-- For `r > 9` the `0`-smoothing has at most one end over each connected component of the end
locus, when the second coordinates of the points of the end locus take countably many values. -/
theorem zeroTangle_hasSimpleEnds : (zeroTangle h9 h10 hZ a₁ b₁ a₂ b₂).HasSimpleEnds := by
  refine pairTangle_hasSimpleEnds _ _ hZc ?_
  rintro ⟨j, b⟩ ⟨j', b'⟩ e
  fin_cases j <;> fin_cases j' <;> cases b <;> cases b' <;>
    first | rfl | (norm_num at e; done) | (norm_num at e; linarith)

/-- For `r > 9` the `∞`-smoothing has at most one end over each connected component of the end
locus, when the second coordinates of the points of the end locus take countably many values. -/
theorem inftyTangle_hasSimpleEnds : (inftyTangle h9 h10 hZ a₁ b₁ a₂ b₂).HasSimpleEnds := by
  have hs8 : smoothAbs 8 = 8 := smoothAbs_of_ge (by norm_num)
  have hs9 : smoothAbs 9 = 9 := smoothAbs_of_ge (by norm_num)
  have hs10 : smoothAbs (-10) = 10 := by
    rw [smoothAbs_of_le_neg (by norm_num)]
    norm_num
  have hsr : smoothAbs (-r) = r := by
    rw [smoothAbs_of_le_neg (by linarith), neg_neg]
  refine pairTangle_hasSimpleEnds _ _ hZc ?_
  rintro ⟨j, b⟩ ⟨j', b'⟩ e
  fin_cases j <;> fin_cases j' <;> cases b <;> cases b' <;>
    first | rfl | (simp [hs8, hs9, hs10, hsr] at e; done) |
      (simp [hs8, hs9, hs10, hsr] at e; linarith)

end SimpleEnds

/-! ### The returning ribbon bounds a disc -/

section Disc

variable {L : Type*} {Z : Set (EuclideanHalfSpace 2)}

/-- The hypothesis on the parameter `r` of the crossing, for `r = 9`. -/
theorem half_lt_abs_nine_sub_ten : (1 : ℝ) / 2 < |(9 : ℝ) - 10| := by norm_num

/-- The family of curves `u ↦ (w ↦ (u exp (-w) cut (-9) 9 w, 9 + u (smoothAbs w - 9)))`,
`w = -9 + 18 t`, at the heights `w`, as a map of the plane of the parameters `(t, u)` to the
thickened half-plane: the cone, with apex over the boundary point `(0, 9)`, over the middle line
of the ribbon `inftyRight 9`. -/
def loopDisc : ℝ × ℝ → EuclideanHalfSpace 2 × ℝ :=
  band (fun p => p.2 * (Real.exp (-param (-9) 9 p.1) * cut (-9) 9 (param (-9) 9 p.1)))
    (fun p => 9 + p.2 * (smoothAbs (param (-9) 9 p.1) - 9)) (fun p => param (-9) 9 p.1)

/-- The first coordinate of the curves of `Skein.HalfPlaneCrossing.loopDisc` is non-negative on the
unit square. -/
theorem loopDisc_nonneg {p : ℝ × ℝ} (hp : p ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) :
    0 ≤ p.2 * (Real.exp (-param (-9) 9 p.1) * cut (-9) 9 (param (-9) 9 p.1)) :=
  mul_nonneg hp.2.1 (mul_nonneg (Real.exp_pos _).le (cut_nonneg _ _ _))

/-- The map `Skein.HalfPlaneCrossing.loopDisc` is continuous on the unit square. -/
theorem continuousOn_loopDisc : ContinuousOn loopDisc (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) := by
  have hw : Continuous fun p : ℝ × ℝ => param (-9) 9 p.1 :=
    (contDiff_param _ _).continuous.comp continuous_fst
  refine (contMDiffOn_band (n := 0) ?_ ?_ ?_ fun q hq => loopDisc_nonneg hq).continuousOn
  · exact contDiffOn_zero.2 (continuous_snd.mul ((Real.continuous_exp.comp hw.neg).mul
      ((contDiff_cut _ _).continuous.comp hw))).continuousOn
  · exact contDiffOn_zero.2 (continuous_const.add (continuous_snd.mul
      ((contDiff_smoothAbs.continuous.comp hw).sub continuous_const))).continuousOn
  · exact contDiffOn_zero.2 hw.continuousOn

/-- The map `Skein.HalfPlaneCrossing.loopDisc` is injective on the unit square, apart from sending
each of the two sides `t = 0` and `t = 1` to one point. -/
theorem loopDisc_injOn {p p' : ℝ × ℝ} (hp : p ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1)
    (hp' : p' ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) (h : loopDisc p = loopDisc p') :
    p = p' ∨ (p.1 = p'.1 ∧ (p.1 = 0 ∨ p.1 = 1)) := by
  obtain ⟨hx, -, hz⟩ := (band_eq_iff
    (x := fun p : ℝ × ℝ => p.2 * (Real.exp (-param (-9) 9 p.1) * cut (-9) 9 (param (-9) 9 p.1)))
    (y := fun p : ℝ × ℝ => 9 + p.2 * (smoothAbs (param (-9) 9 p.1) - 9))
    (z := fun p : ℝ × ℝ => param (-9) 9 p.1) (loopDisc_nonneg hp) (loopDisc_nonneg hp')).1 h
  have ht : p.1 = p'.1 := param_injective (by norm_num) hz
  by_cases h0 : cut (-9) 9 (param (-9) 9 p.1) = 0
  · right
    refine ⟨ht, ?_⟩
    have h1 := hp.1.1
    have h2 := hp.1.2
    rcases cut_eq_zero_iff.1 h0 with h0 | h0
    · left
      unfold param at h0
      linarith
    · right
      unfold param at h0
      linarith
  · left
    rw [← ht] at hx
    exact Prod.ext ht (mul_right_cancel₀ (mul_ne_zero (Real.exp_pos _).ne' h0) hx)

variable (hZ : pt 0 (-8) ∈ Z ∧ pt 0 9 ∈ Z ∧ pt 0 (-10) ∈ Z ∧ pt 0 9 ∈ Z) (a₁ b₁ a₂ b₂ : L)

/-- The `∞`-smoothing of the crossing with `r = 9`, without its first ribbon: the stated tangle
of the ribbon `inftyLeft`, whose ends over `(0, -10)` and `(0, -8)` carry the labels `a₂` and
`a₁`. -/
def inftyLeftTangle : StatedTangle (𝓡∂ 2) Z L :=
  ⟨(bandSystemSet (Fin.elim0 : Fin 0 → ℝ × ℝ → EuclideanHalfSpace 2 × ℝ)
      (fun _ : Fin 1 => ribbonBand (fun w => Real.exp (-w)) (fun w => -smoothAbs w)
        (fun w => w) (-10) 8),
    bandEnds (fun _ : Fin 1 => ribbonBand (fun w => Real.exp (-w)) (fun w => -smoothAbs w)
        (fun w => w) (-10) 8) (fun _ b => bif b then a₁ else a₂)),
    ⟨0, 1, Fin.elim0,
      fun _ => ribbonBand (fun w => Real.exp (-w)) (fun w => -smoothAbs w) (fun w => w) (-10) 8,
      fun _ b => bif b then a₁ else a₂,
      (isTangleParam_inftySmoothing le_rfl half_lt_abs_nine_sub_ten hZ).comp_injective
        (f := fun _ : Fin 1 => (1 : Fin 2)) (fun _ _ _ => Subsingleton.elim _ _),
      rfl, rfl⟩⟩

/-- The set of points of the `∞`-smoothing without its first ribbon is the ribbon
`inftyLeft`. -/
theorem inftyLeftTangle_fst : (inftyLeftTangle hZ a₁ a₂).1.1 = inftyLeft := by
  change bandSystemSet _ _ = _
  rw [bandSystemSet_fin_zero_one, inftyLeft,
    image_ribbonBand (fun w => (Real.exp_pos _).le) (by norm_num)]

/-- The ends of the `∞`-smoothing without its first ribbon: the end segments over the boundary
points `(0, -10)` and `(0, -8)` at the heights `-10` and `8`, with the labels `a₂` and `a₁`. -/
theorem inftyLeftTangle_snd (l : L) :
    (inftyLeftTangle hZ a₁ a₂).1.2 l =
      {x | (a₂ = l ∧ x ∈ endSeg (-10) (-10)) ∨ (a₁ = l ∧ x ∈ endSeg (-8) 8)} := by
  have hs8 : -smoothAbs 8 = -8 := by rw [smoothAbs_of_ge (by norm_num)]
  have hs10 : -smoothAbs (-10) = -10 := by
    rw [smoothAbs_of_le_neg (by norm_num)]
    norm_num
  have h0 := exists_ribbonBand_zero_eq (fun w => Real.exp (-w)) (fun w => -smoothAbs w)
    (fun w => w) (-10) 8
  have h1 := exists_ribbonBand_one_eq (fun w => Real.exp (-w)) (fun w => -smoothAbs w)
    (fun w => w) (-10) 8
  simp only [hs8, hs10] at h0 h1
  ext x
  change x ∈ bandEnds (fun _ : Fin 1 => ribbonBand (fun w => Real.exp (-w))
    (fun w => -smoothAbs w) (fun w => w) (-10) 8) (fun _ b => bif b then a₁ else a₂) l ↔ _
  rw [mem_bandEnds_fin_one]
  simp only [cond_false, cond_true]
  constructor
  · rintro ⟨s, hs, ⟨e, hx⟩ | ⟨e, hx⟩⟩
    · exact Or.inl ⟨e, (h0 x).1 ⟨s, hs, hx⟩⟩
    · exact Or.inr ⟨e, (h1 x).1 ⟨s, hs, hx⟩⟩
  · rintro (⟨e, hx⟩ | ⟨e, hx⟩)
    · obtain ⟨s, hs, hx⟩ := (h0 x).2 hx
      exact ⟨s, hs, Or.inl ⟨e, hx⟩⟩
    · obtain ⟨s, hs, hx⟩ := (h1 x).2 hx
      exact ⟨s, hs, Or.inr ⟨e, hx⟩⟩

/-- **The returning ribbon bounds a disc.**  For `r = 9` the `∞`-smoothing of the crossing is the
union of the tangle of its second ribbon and of its first ribbon, which leaves the boundary
point `(0, 9)` at the height `-9` and comes back to it at the height `9`, and which bounds a
disc together with the vertical segment between its end points: the cone
`Skein.HalfPlaneCrossing.loopDisc` over its middle line. -/
theorem exists_inftyTangle_disc :
    ∃ (n m : ℕ) (c : Fin n → ℝ × ℝ → EuclideanHalfSpace 2 × ℝ)
      (a : Fin m → ℝ × ℝ → EuclideanHalfSpace 2 × ℝ) (σ : Fin m → Bool → L) (j : Fin m)
      (D : ℝ × ℝ → EuclideanHalfSpace 2 × ℝ),
      IsTangleParam (𝓡∂ 2) Z c a ∧
      (inftyTangle le_rfl half_lt_abs_nine_sub_ten hZ a₁ b₁ a₂ b₂).1 =
        (bandSystemSet c a, bandEnds a σ) ∧
      (inftyLeftTangle hZ a₁ a₂).1 =
        (bandSystemSet c a \ a j '' bandRect, fun l => bandEnds a σ l \ a j '' bandRect) ∧
      ContinuousOn D (Icc 0 1 ×ˢ Icc 0 1) ∧
      (∀ t ∈ Icc (0 : ℝ) 1, D (t, 1) = a j (t, 0) ∧ (D (t, 0)).1 ∈ Z) ∧
      (∀ u ∈ Icc (0 : ℝ) 1, D (0, u) = a j (0, 0) ∧ D (1, u) = a j (1, 0)) ∧
      (∀ p ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1, ∀ p' ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1,
        D p = D p' → p = p' ∨ (p.1 = p'.1 ∧ (p.1 = 0 ∨ p.1 = 1))) ∧
      Disjoint (D '' (Icc 0 1 ×ˢ Icc 0 1)) (inftyLeftTangle hZ a₁ a₂).1.1 := by
  have hpar := isTangleParam_inftySmoothing le_rfl half_lt_abs_nine_sub_ten hZ
  have hs9 : smoothAbs 9 = 9 := smoothAbs_of_ge (by norm_num)
  have hs9' : smoothAbs (-9) = 9 := by
    rw [smoothAbs_of_le_neg (by norm_num)]
    norm_num
  refine ⟨0, 2, _, _, ![fun b => bif b then b₂ else b₁, fun b => bif b then a₁ else a₂], 0,
    loopDisc, hpar, rfl, ?_, continuousOn_loopDisc, ?_, ?_,
    fun p hp p' hp' h => loopDisc_injOn hp hp' h, ?_⟩
  · refine Prod.ext hpar.bandSystemSet_sdiff_zero.symm (funext fun l => ?_)
    exact (hpar.bandEnds_sdiff_zero
      ![fun b => bif b then b₂ else b₁, fun b => bif b then a₁ else a₂] l).symm
  · intro t _
    constructor
    · simp only [loopDisc, band, Matrix.cons_val_zero, ribbonBand_apply, curve, one_mul,
        mul_zero, add_zero, add_sub_cancel]
    · simp only [loopDisc, band, zero_mul, add_zero]
      exact hZ.2.1
  · intro u _
    constructor
    · simp only [loopDisc, band, Matrix.cons_val_zero, ribbonBand_apply, curve, param_zero,
        cut_eq_zero_iff.2 (Or.inl le_rfl), mul_zero, add_zero, hs9', sub_self]
    · simp only [loopDisc, band, Matrix.cons_val_zero, ribbonBand_apply, curve, param_one,
        cut_eq_zero_iff.2 (Or.inr le_rfl), mul_zero, add_zero, hs9, sub_self]
  · rw [inftyLeftTangle_fst, disjoint_left]
    rintro x ⟨p, hp, rfl⟩ hx
    obtain ⟨w, -, -, h1, -⟩ := mem_inftyLeft.1 hx
    have hval : (loopDisc p).1.val 1 = 9 + p.2 * (smoothAbs (param (-9) 9 p.1) - 9) :=
      pt_val_one _ _
    rw [hval] at h1
    have hs := one_le_smoothAbs (param (-9) 9 p.1)
    have hs' := smoothAbs_pos w
    have h2 := hp.2.1
    have h3 := hp.2.2
    nlinarith

end Disc

end Skein.HalfPlaneCrossing
