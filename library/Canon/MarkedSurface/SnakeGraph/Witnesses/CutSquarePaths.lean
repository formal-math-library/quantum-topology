/-
Paths of triangles and curves in the square cut along its vertical diagonal.
-/
import Canon.Lemmas.MarkedSurface.TaggedArc.Homeomorph
import Canon.Lemmas.Surface.TriangulationOfSides
import Canon.MarkedSurface.SnakeGraph.CrossingPath
import Canon.MarkedSurface.SnakeGraph.Witnesses.CutSquare
import Canon.MarkedSurface.TaggedArc.Witnesses.SquareCurves

/-!
# Paths and curves of the cut square

The two paths through the diagonal, the path inside the first triangle, and two curves from the
bottom corner to the top one, both isotopic to the diagonal: one bowed into the first triangle,
one crossing the diagonal in the middle; and the horizontal diagonal as a curve.
-/

noncomputable section

namespace MarkedSurface.CutSquare

open Set Manifold SquareModel Surface Surface.IdealTriangulation
open Surface.MarkedSquare (toDisc sqA sqB squareHomeomorph ofDisc)
open scoped Manifold

/-- A crossing of the diagonal uses up both sides that lie on it. -/
theorem eq_or_eq_of_side : ∀ (a b : Fin 2) (x y : Fin 3), CutSquare.side a x = Sum.inl 0 →
    CutSquare.side b y = Sum.inl 0 → (a, x) ≠ (b, y) → ∀ (f : Fin 2) (k : Fin 3),
      CutSquare.side f k = Sum.inl 0 → (f, k) = (a, x) ∨ (f, k) = (b, y) := by
  decide

/-- The path from the left triangle through the diagonal into the right one. -/
def across : CrossingPath realisation.triangulation.side 1 where
  exists_triangulation := realisation.triangulation.exists_side_eq
  face := fun j => (![1, 0] : Fin 2 → Fin 2) j
  exit := ![0]
  entry := ![2]
  label := ![0]
  side_exit j := by fin_cases j; rfl
  side_entry j := by fin_cases j; rfl
  exit_ne_entry j := by fin_cases j; simp; decide
  entry_ne_exit j j' h := by fin_cases j; fin_cases j'; simp at h

/-- The path from the right triangle through the diagonal into the left one. -/
def down : CrossingPath realisation.triangulation.side 1 where
  exists_triangulation := realisation.triangulation.exists_side_eq
  face := fun j => (![0, 1] : Fin 2 → Fin 2) j
  exit := ![2]
  entry := ![0]
  label := ![0]
  side_exit j := by fin_cases j; rfl
  side_entry j := by fin_cases j; rfl
  exit_ne_entry j := by fin_cases j; simp; decide
  entry_ne_exit j j' h := by fin_cases j; fin_cases j'; simp at h

/-- The path inside the right triangle. -/
def inside : CrossingPath realisation.triangulation.side 0 where
  exists_triangulation := realisation.triangulation.exists_side_eq
  face := fun _ => (0 : Fin 2)
  exit := ![]
  entry := ![]
  label := ![]
  side_exit := finZeroElim
  side_entry := finZeroElim
  exit_ne_entry := finZeroElim
  entry_ne_exit := finZeroElim

/-- The diagonal is the only inner side of either triangle, so a path crosses it at most once. -/
theorem length_le_one : ∀ d (_ : CrossingPath realisation.triangulation.side d), d ≤ 1 := by
  intro d c
  by_contra hd
  have key : ∀ (f : Fin 2) (k l : Fin 3) (a b : Fin 1),
      side f k = Sum.inl a → side f l = Sum.inl b → k = l := by decide
  let j : Fin d := ⟨0, by omega⟩
  let j' : Fin d := ⟨1, by omega⟩
  have hf : c.face j.succ = c.face j'.castSucc := rfl
  exact c.entry_ne_exit j j' rfl
    (key _ _ _ _ _ (c.side_entry j) (hf ▸ c.side_exit j'))

/-- The second coordinate of a curve over the first one. -/
def bend (e : ℝ → ℝ) (s : unitInterval) : unitInterval × unitInterval :=
  (s, projIcc 0 1 zero_le_one ((s : ℝ) + e s))

/-- A curve from corner to corner over the first coordinate, as a curve in the disc. -/
def bendCurve (e : ℝ → ℝ) (s : ℝ) : Disc :=
  toDisc (bend e (projIcc 0 1 zero_le_one s))

/-- The bottom and the top corner are the south and the north pole. -/
theorem toDisc_corners :
    toDisc ((0 : unitInterval), 0) = south ∧ toDisc ((1 : unitInterval), 1) = north := by
  constructor <;> refine ext_coords ?_ ?_ <;>
    simp [Surface.MarkedSquare.toDisc_val_zero, Surface.MarkedSquare.toDisc_val_one, sqA, sqB,
      DiscSquare.discX, DiscSquare.discY, DiscSquare.den, south, north]

/-- Such a curve, strictly inside the square between its ends, represents the vertical
diagonal, is injective and has marked ends. -/
theorem bendCurve_spec (e : ℝ → ℝ) (he : Continuous e) (h0 : e 0 = 0) (h1 : e 1 = 0)
    (hmid : ∀ s, 0 < s → s < 1 → 0 < s + e s ∧ s + e s < 1) :
    ContinuousOn (bendCurve e) (Icc 0 1) ∧
      (diameterArc 1).IsRepresentative (bendCurve e '' Icc 0 1) ∧
      InjOn (bendCurve e) (Icc 0 1) ∧ bendCurve e 0 ∈ marked ∧ bendCurve e 1 ∈ marked := by
  set γ : unitInterval → Disc := fun s => toDisc (bend e s) with hγ
  have hγc : Continuous γ := Surface.MarkedSquare.continuous_toDisc.comp
    (continuous_id.prodMk (continuous_projIcc.comp
      (continuous_subtype_val.add (he.comp continuous_subtype_val))))
  have hcurve : ∀ s : ℝ, bendCurve e s = γ (projIcc 0 1 zero_le_one s) := fun _ => rfl
  have hs : γ 0 = south := by
    simp only [hγ, bend, Icc.coe_zero, h0, add_zero, projIcc_left]
    exact toDisc_corners.1
  have hn : γ 1 = north := by
    simp only [hγ, bend, Icc.coe_one, h1, add_zero, projIcc_right]
    exact toDisc_corners.2
  have hm : south ∈ marked ∧ north ∈ marked := by simp [marked]
  have hinj : Function.Injective γ := fun a b h =>
    congrArg Prod.fst (squareHomeomorph.injective h)
  have hin : ∀ t, t ≠ 0 → t ≠ 1 → γ t ∉ marked ∧ γ t ∉ (𝓡∂ 2).boundary Disc := by
    intro t n0 n1
    have t0 : 0 < (t : ℝ) := lt_of_le_of_ne t.2.1 fun h => n0 (Subtype.ext h.symm)
    have t1 : (t : ℝ) < 1 := lt_of_le_of_ne t.2.2 fun h => n1 (Subtype.ext h)
    obtain ⟨v0, v1⟩ := hmid t t0 t1
    have hb : γ t ∉ (𝓡∂ 2).boundary Disc := by
      rw [ClosedBall.boundary_eq, mem_ofPred_eq, hγ, Surface.MarkedSquare.norm_toDisc_eq_one_iff]
      simp only [bend, sqA, sqB, projIcc_of_mem _ (⟨v0.le, v1.le⟩ : _ ∈ Icc (0 : ℝ) 1),
        sq_eq_one_iff]
      rintro ((h | h) | (h | h)) <;> linarith
    exact ⟨fun h => hb (marked_subset_boundary h), hb⟩
  have hne : γ 0 ≠ γ 1 := fun h => zero_ne_one (α := unitInterval) (hinj h)
  obtain ⟨h, hfix, him, hiso⟩ := exists_straightening γ hγc (hs ▸ hm.1) (hn ▸ hm.2) hne
    (fun a b hab => Or.inl (hinj hab)) hin
  have hseg : segmentSet (γ 0) (γ 1) = diameter 1 := by
    rw [hs, hn]
    ext y
    rw [segmentSet, mem_ofPred_eq, segment_eq_image, planePoint_eq, planePoint_eq, planePoint_eq]
    constructor
    · rintro ⟨u, -, hu⟩
      show y.val 0 = 0
      simpa [south, north] using (congrArg Complex.re hu).symm
    · intro hy
      have hy' : y.val 0 = 0 := hy
      have hb := sq_add_sq_le y
      have hl : |y.val 1| ≤ 1 := (sq_le_one_iff_abs_le_one _).1 (by nlinarith)
      obtain ⟨l0, l1⟩ := abs_le.1 hl
      refine ⟨(y.val 1 + 1) / 2, ⟨by linarith, by linarith⟩, ?_⟩
      simp [Complex.ext_iff, south, north, hy']
      ring
  rw [him, hseg] at hiso
  have hfixm : ∀ x ∈ marked, h x = x := fun x hx => hfix x (marked_subset_boundary hx)
  have hsm : h.symm '' (marked : Set Disc) = marked := by
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      rwa [show h.symm y = y from h.symm_apply_eq.2 (hfixm y hy).symm]
    · exact fun hx => ⟨x, hx, h.symm_apply_eq.2 (hfixm x hx).symm⟩
  have himage : bendCurve e '' Icc 0 1 = range γ := by
    ext y
    constructor
    · rintro ⟨s, -, rfl⟩
      exact ⟨_, rfl⟩
    · rintro ⟨t, rfl⟩
      exact ⟨t, t.2, by rw [hcurve, projIcc_val]⟩
  have hC : IsSimpleArcCurve (𝓡∂ 2) marked (range γ) := by
    have : range γ = h.symm '' diameter 1 := by
      rw [← hseg, ← him, Homeomorph.image_symm, Homeomorph.preimage_image]
    rw [this]
    exact (isSimpleArcCurve_diameter 1).image hsm
  refine ⟨(hγc.comp continuous_projIcc).continuousOn, ?_, fun a ha b hb hab => ?_, ?_, ?_⟩
  · rw [himage]
    exact ⟨hC, Quot.sound hiso⟩
  · simpa [projIcc_of_mem _ ha, projIcc_of_mem _ hb] using congrArg Subtype.val
      (hinj hab : projIcc 0 1 _ a = projIcc 0 1 _ b)
  · rw [hcurve, projIcc_left]
    exact hs ▸ hm.1
  · rw [hcurve, projIcc_right]
    exact hn ▸ hm.2

/-- The horizontal diagonal as a curve in the unit square. -/
def horizontal (s : ℝ) : Disc :=
  toDisc (projIcc 0 1 zero_le_one s, unitInterval.symm (projIcc 0 1 zero_le_one s))

/-- The curve fills the horizontal diagonal. -/
theorem image_horizontal : horizontal '' Icc 0 1 = diameter 0 := by
  ext y
  constructor
  · rintro ⟨s, -, rfl⟩
    show (horizontal s).val 1 = 0
    simp only [horizontal]
    generalize projIcc 0 1 _ s = p
    simp [Surface.MarkedSquare.toDisc_val_one, sqB, DiscSquare.discY, unitInterval.coe_symm_eq]
  · intro hy
    have hy' : y.val 1 = 0 := hy
    have hB := Surface.MarkedSquare.sqB_ofDisc y
    rw [hy', mul_zero, sqB] at hB
    refine ⟨(ofDisc y).1, (ofDisc y).1.2, ?_⟩
    rw [horizontal, projIcc_val, show ((ofDisc y).1, unitInterval.symm (ofDisc y).1) = ofDisc y
      from Prod.ext rfl (Subtype.ext (by rw [unitInterval.coe_symm_eq]; linarith))]
    exact squareHomeomorph.apply_symm_apply y

/-- The curve is injective, has marked ends and represents the horizontal diagonal. -/
theorem horizontal_spec :
    ContinuousOn horizontal (Icc 0 1) ∧
      (diameterArc 0).IsRepresentative (horizontal '' Icc 0 1) ∧
      InjOn horizontal (Icc 0 1) ∧ horizontal 0 ∈ marked ∧ horizontal 1 ∈ marked := by
  have hmem : ∀ s : ℝ, s = 0 ∨ s = 1 → horizontal s ∈ marked := fun s hs => by
    rw [← Finset.mem_coe, coe_marked, horizontal, Surface.MarkedSquare.toDisc_mem_marks_iff]
    rcases hs with rfl | rfl <;> simp [squareCorners]
  refine ⟨(Surface.MarkedSquare.continuous_toDisc.comp (continuous_projIcc.prodMk
    (unitInterval.continuous_symm.comp continuous_projIcc))).continuousOn, ?_,
    fun a ha b hb h => ?_, hmem 0 (Or.inl rfl), hmem 1 (Or.inr rfl)⟩
  · rw [image_horizontal]
    exact ⟨isSimpleArcCurve_diameter 0, rfl⟩
  · have := congrArg Prod.fst (squareHomeomorph.injective h)
    simpa [projIcc_of_mem _ ha, projIcc_of_mem _ hb] using this

end MarkedSurface.CutSquare

end
