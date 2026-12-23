/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Surface.BoundaryGluing.ModelBands
import Canon.Lemmas.Surface.LoneBandNormalForm
import Canon.Lemmas.Topology.CircleInvolution

/-!
# The small circles of the model of a gluing, in coordinates

The small circle of a lone band of the disc with bands `Surface.BandModel.loneCarrier` is made
of the inner side of the band and of an arc of the unit circle between the two sides of the
band.  A parametrisation of it by the circle which runs through the eight arcs of
`Surface.BandModel.holeChain8` is given here in coordinates: the point `(0, t)` of the band has
the angle `2π (7 - 6 t) / 8` (`Surface.BandModel.holeInner`), and the point of parameter
`x ∈ [0, 2]` of the unit circle (`Surface.BandModel.rimPoint`) has the angle `2π (7 + x) / 8`
(`Surface.BandModel.holeRim`).  The half turn of the circle then moves the inner side of the
band by two thirds of its length, and exchanges its middle third with the arc of the unit
circle; the points of that arc, other than its ends, lie on no band.

The file also collects what the bands `Surface.BandModel.gluedBand` of the model of a gluing
inherit from the bands of the disc with bands.

## Main definitions

* `Surface.BandModel.rimPoint`: the points of a small circle on the unit circle.
* `Surface.BandModel.holeInner`, `Surface.BandModel.holeRim`: the two parts of the parameter
  circle.

## Main statements

* `Surface.BandModel.apply_holeInner`, `Surface.BandModel.apply_holeRim`: the parametrisation
  in coordinates.
* `Surface.BandModel.neg_holeInner_add`, `Surface.BandModel.neg_holeInner_sub`,
  `Surface.BandModel.neg_holeInner_eq_holeRim`, `Surface.BandModel.neg_holeRim`: the half turn.
* `Surface.BandModel.loneBand_ne_rimPoint`: the open arc of a small circle on the unit circle
  meets no band.
* `Surface.BandModel.gluedBand_eq_gluedBand_iff`,
  `Surface.BandModel.gluedBand_mem_range_disc_iff`: the bands of the model of a gluing are
  embedded, pairwise disjoint, and meet the disc in two sides.
-/

open Set Function Metric Topology

/-- The image of a compact simply connected set under a map into a Hausdorff space which is
continuous and injective on the set is simply connected. -/
theorem IsSimplyConnected.image_of_injOn {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [T2Space Y] {s : Set X} (hs : IsSimplyConnected s) (hc : IsCompact s) {f : X → Y}
    (hf : ContinuousOn f s) (hinj : InjOn f s) : IsSimplyConnected (f '' s) := by
  have : CompactSpace s := isCompact_iff_compactSpace.1 hc
  have : SimplyConnectedSpace s := hs
  have hemb : IsEmbedding (s.domRestrict f) :=
    (hf.domRestrict.isClosedEmbedding (injOn_iff_injective.1 hinj)).isEmbedding
  have huniv : IsSimplyConnected (univ : Set s) :=
    (Homeomorph.Set.univ s).toHomotopyEquiv.simplyConnectedSpace
  have himg : s.domRestrict f '' univ = f '' s := by
    rw [image_univ, range_domRestrict]
  exact himg ▸ hemb.isSimplyConnected_image.mpr huniv

noncomputable section

namespace Surface

namespace BandModel

variable {G : ℕ}

/-! ### Points of the unit circle -/

/-- Two of the `8 G` angles of the model, measured in steps from the beginning of a handle, give
the same point of the circle only if they are the same angle of the same handle. -/
theorem eq_of_exp_step_eq (i i' : Fin G) {α β : ℝ} (hα : α ∈ Ico (0 : ℝ) 8)
    (hβ : β ∈ Ico (0 : ℝ) 8)
    (h : Circle.exp (step G * (8 * i + α)) = Circle.exp (step G * (8 * i' + β))) :
    i = i' ∧ α = β := by
  have hG : 0 < G := i.pos
  have hσ := step_pos hG
  obtain ⟨m, hm⟩ := Circle.exp_eq_exp.mp h
  rw [two_pi_eq hG] at hm
  have key : (8 : ℝ) * (((i : ℤ) - (i' : ℤ) - (G : ℤ) * m : ℤ) : ℝ) = β - α := by
    apply mul_left_cancel₀ hσ.ne'
    push_cast
    linear_combination hm
  have h1 : (-1 : ℝ) < (((i : ℤ) - (i' : ℤ) - (G : ℤ) * m : ℤ) : ℝ) := by
    linarith [hα.1, hα.2, hβ.1, hβ.2]
  have h2 : (((i : ℤ) - (i' : ℤ) - (G : ℤ) * m : ℤ) : ℝ) < 1 := by
    linarith [hα.1, hα.2, hβ.1, hβ.2]
  have h3 : -1 < (i : ℤ) - (i' : ℤ) - (G : ℤ) * m := by exact_mod_cast h1
  have h4 : (i : ℤ) - (i' : ℤ) - (G : ℤ) * m < 1 := by exact_mod_cast h2
  have h5 : (i : ℤ) - (i' : ℤ) - (G : ℤ) * m = 0 := by omega
  rw [h5] at key
  have hαβ : α = β := by
    have : (8 : ℝ) * ((0 : ℤ) : ℝ) = β - α := key
    simp only [Int.cast_zero, mul_zero] at this
    linarith
  refine ⟨?_, hαβ⟩
  have hi : (i : ℤ) < G := by exact_mod_cast i.isLt
  have hi' : (i' : ℤ) < G := by exact_mod_cast i'.isLt
  have hi0 : (0 : ℤ) ≤ i := by positivity
  have hi'0 : (0 : ℤ) ≤ i' := by positivity
  have hm0 : m = 0 := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have : (G : ℤ) * m ≤ (G : ℤ) * (-1) :=
        mul_le_mul_of_nonneg_left (by omega) (by positivity)
      omega
    · have : (G : ℤ) * 1 ≤ (G : ℤ) * m :=
        mul_le_mul_of_nonneg_left (by omega) (by positivity)
      omega
  rw [hm0] at h5
  exact Fin.ext (by omega)

/-- The point of the unit circle at the parameter `x` of the part of the small circle of the
handle `i` on the unit circle: the parameter runs through `[0, 2]` from the side `t = 0` to the
side `t = 1` of the band `H i`, along the arcs `1`, `2`, `3` of the handle. -/
def rimPoint (G : ℕ) (i : Fin G) (x : ℝ) : ℂ × ℝ :=
  ((Circle.exp (step G * (8 * i + 1 + 3 * x / 2)) : ℂ), 0)

/-- The points of the small circle on the unit circle are points of the disc. -/
theorem rimPoint_mem_range_disc (i : Fin G) (x : ℝ) : rimPoint G i x ∈ range disc :=
  ⟨⟨(Circle.exp (step G * (8 * i + 1 + 3 * x / 2)) : ℂ), by
    rw [mem_closedBall, dist_zero_right, Circle.norm_coe]⟩, rfl⟩

/-- A point of the small circle of a lone band strictly between the two sides of the band lies
on no band of the model. -/
theorem loneBand_ne_rimPoint {g n : ℕ} (k : Fin n) {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 2)
    (j : (Fin g ⊕ Fin g) ⊕ Fin n) (z : unitInterval × unitInterval) :
    loneBand g n j z ≠ rimPoint (g + n) (Fin.natAdd g k) x := by
  intro h
  have hmem : loneBand g n j z ∈ range (loneBand g n j) ∩ range disc :=
    ⟨mem_range_self z, h ▸ rimPoint_mem_range_disc _ _⟩
  rw [range_loneBand_inter_range_disc] at hmem
  have hx1 : (1 + 3 * x / 2 : ℝ) ∈ Ico (0 : ℝ) 8 := ⟨by linarith [hx.1], by linarith [hx.2]⟩
  -- a point of an arc of the unit circle which is the point of the small circle
  have harc : ∀ (i' : Fin (g + n)) (c : ℕ) (s : unitInterval), (c : ℝ) < 7 →
      arc (g + n) i' c s = loneBand g n j z →
      i' = Fin.natAdd g k ∧ (c : ℝ) + s = 1 + 3 * x / 2 := by
    intro i' c s hc hs
    rw [h, arc_apply] at hs
    have h1 : Circle.exp (step (g + n) * (8 * i' + (c + s))) =
        Circle.exp (step (g + n) * (8 * (Fin.natAdd g k : Fin (g + n)) + (1 + 3 * x / 2))) := by
      refine Circle.ext ?_
      have := congrArg Prod.fst hs
      simp only [rimPoint] at this
      rw [← add_assoc, ← add_assoc]
      exact this
    exact eq_of_exp_step_eq i' _ ⟨by have := s.2.1; positivity, by linarith [s.2.2]⟩ hx1 h1
  have hne : ∀ j' : Fin g, Fin.castAdd n j' ≠ Fin.natAdd g k := fun j' e => by
    have := congrArg Fin.val e
    simp only [Fin.val_castAdd, Fin.val_natAdd] at this
    omega
  rcases j with (j | j) | j
  · -- a band `V` of a full handle
    change bandV (g + n) (Fin.castAdd n j) z ∈ bandV (g + n) (Fin.castAdd n j) '' _ at hmem
    rw [image_bandV_sides] at hmem
    rcases hmem with ⟨s, hs⟩ | ⟨s, hs⟩
    · exact hne j (harc _ 2 s (by norm_num) hs).1
    · exact hne j (harc _ 6 s (by norm_num) hs).1
  · -- a band `H` of a full handle
    change bandH (g + n) (Fin.castAdd n j) z ∈ bandH (g + n) (Fin.castAdd n j) '' _ at hmem
    rw [image_bandH_sides] at hmem
    rcases hmem with ⟨s, hs⟩ | ⟨s, hs⟩
    · exact hne j (harc _ 0 s (by norm_num) hs).1
    · exact hne j (harc _ 4 s (by norm_num) hs).1
  · -- a lone band
    change bandH (g + n) (Fin.natAdd g j) z ∈ bandH (g + n) (Fin.natAdd g j) '' _ at hmem
    rw [image_bandH_sides] at hmem
    rcases hmem with ⟨s, hs⟩ | ⟨s, hs⟩
    · have := (harc _ 0 s (by norm_num) hs).2
      have h0 := s.2.2
      have := hx.1
      push_cast at *
      linarith
    · have := (harc _ 4 s (by norm_num) hs).2
      have h0 := s.2.1
      have := hx.2
      push_cast at *
      linarith

/-! ### The eight arcs of a small circle -/

/-- The first of the eight arcs of the small circle of a lone band is the second half of its
part on the unit circle. -/
theorem holeChain8_getElem_zero (i : Fin G) (s : unitInterval) :
    ((holeChain8 G i)[0]'(by rw [length_holeChain8]; norm_num)) s = rimPoint G i (1 + s) := by
  show (((Circle.exp ((1 - (s : ℝ)) * (step G * (8 * i + 5 / 2)) +
    s * (step G * (8 * i + 4))) : Circle) : ℂ), (0 : ℝ)) = _
  rw [rimPoint]
  congr 3
  ring

/-- The last of the eight arcs of the small circle of a lone band is the first half of its
part on the unit circle. -/
theorem holeChain8_getElem_seven (i : Fin G) (s : unitInterval) :
    ((holeChain8 G i)[7]'(by rw [length_holeChain8]; norm_num)) s = rimPoint G i s := by
  have h : (holeChain8 G i)[7]'(by rw [length_holeChain8]; norm_num) =
      discArc disc (step G * (8 * i + 1)) (step G * (8 * i + 5 / 2)) := by
    simp [holeChain8, subdivideArc]
  rw [h]
  show (((Circle.exp ((1 - (s : ℝ)) * (step G * (8 * i + 1)) +
    s * (step G * (8 * i + 5 / 2))) : Circle) : ℂ), (0 : ℝ)) = _
  rw [rimPoint]
  congr 3
  ring

/-- The six arcs in the middle of the small circle of a lone band are the six equal pieces of
the inner side of the band, from the side `t = 1` to the side `t = 0`. -/
theorem holeChain8_getElem_succ (i : Fin G) {m : ℕ} (hm : m < 6) (s : unitInterval) :
    ((holeChain8 G i)[m + 1]'(by rw [length_holeChain8]; omega)) s =
      bandH G i (0, unitInterval.symm (subInterval 6 m hm s)) := by
  have h : (holeChain8 G i)[m + 1]'(by rw [length_holeChain8]; omega) =
      ((bandH G i).comp squareLeft).comp (subInterval 6 m hm) := by
    rw [← getElem_subdivideArc hm]
    simp only [holeChain8, List.singleton_append]
    rw [List.getElem_append_left (by
      rw [List.length_cons, length_subdivideArc]
      omega)]
    rfl
  rw [h]
  rfl

/-! ### The parameter circle -/

/-- The parameter, on the small circle of a lone band, of the point `(0, t)` of the inner side
of the band: the angle `2π (7 - 6 t) / 8`. -/
def holeInner (t : ℝ) : Circle := Circle.exp (2 * Real.pi * (7 - 6 * t) / 8)

/-- The parameter, on the small circle of a lone band, of the point `x` of its part on the unit
circle: the angle `2π (7 + x) / 8`. -/
def holeRim (x : ℝ) : Circle := Circle.exp (2 * Real.pi * (7 + x) / 8)

/-- The half turn moves the inner side of the band back by two thirds of its length. -/
theorem neg_holeInner_sub (t : ℝ) : -holeInner t = holeInner (t - 2 / 3) := by
  rw [holeInner, holeInner, ← Circle.exp_add_pi]
  refine congrArg Circle.exp ?_
  ring

/-- The half turn moves the inner side of the band forward by two thirds of its length. -/
theorem neg_holeInner_add (t : ℝ) : -holeInner t = holeInner (t + 2 / 3) := by
  have h := neg_holeInner_sub (t + 2 / 3)
  rw [add_sub_cancel_right] at h
  rw [← h, neg_neg]

/-- The half turn maps the middle third of the inner side of the band to the unit circle. -/
theorem neg_holeInner_eq_holeRim (t : ℝ) : -holeInner t = holeRim (4 - 6 * t) := by
  rw [holeInner, holeRim, ← Circle.exp_add_pi]
  refine congrArg Circle.exp ?_
  ring

/-- The half turn maps the part of the small circle on the unit circle to the middle third of
the inner side of the band. -/
theorem neg_holeRim (x : ℝ) : -holeRim x = holeInner ((4 - x) / 6) := by
  have h := neg_holeInner_eq_holeRim ((4 - x) / 6)
  rw [show 4 - 6 * ((4 - x) / 6) = x by ring] at h
  rw [← h, neg_neg]

/-- The reflection of the parameter circle reverses the inner side of the band. -/
theorem inv_holeInner (t : ℝ) : (holeInner t)⁻¹ = holeInner (1 - t) := by
  rw [holeInner, holeInner, ← Circle.exp_neg,
    ← Circle.periodic_exp (-(2 * Real.pi * (7 - 6 * t) / 8))]
  refine congrArg Circle.exp ?_
  ring

/-- The reflection of the parameter circle reverses the part of the small circle on the unit
circle. -/
theorem inv_holeRim (x : ℝ) : (holeRim x)⁻¹ = holeRim (2 - x) := by
  rw [holeRim, holeRim, ← Circle.exp_neg,
    ← Circle.periodic_exp (-(2 * Real.pi * (7 + x) / 8)),
    ← Circle.periodic_exp (-(2 * Real.pi * (7 + x) / 8) + 2 * Real.pi)]
  refine congrArg Circle.exp ?_
  ring

/-- Every point of the parameter circle is a point of the inner side of the band or a point of
the open arc of the unit circle between the two sides of the band. -/
theorem exists_eq_holeInner_or_holeRim (u : Circle) :
    (∃ t : unitInterval, u = holeInner t) ∨ ∃ x ∈ Ioo (0 : ℝ) 2, u = holeRim x := by
  have hpi := Real.pi_pos
  obtain ⟨c, hc1, hc2, rfl⟩ : ∃ c : ℝ, -4 < c ∧ c ≤ 4 ∧
      u = Circle.exp (2 * Real.pi * c / 8) := by
    refine ⟨4 * Complex.arg (u : ℂ) / Real.pi, ?_, ?_, ?_⟩
    · rw [lt_div_iff₀ hpi]
      linarith [Complex.neg_pi_lt_arg (u : ℂ)]
    · rw [div_le_iff₀ hpi]
      linarith [Complex.arg_le_pi (u : ℂ)]
    · refine (Circle.exp_arg u).symm.trans (congrArg Circle.exp ?_)
      field_simp
      ring
  by_cases h : 1 ≤ c
  · refine Or.inl ⟨⟨(7 - c) / 6, by linarith, by linarith⟩, congrArg Circle.exp ?_⟩
    simp only
    ring
  · rw [not_le] at h
    have hu' : Circle.exp (2 * Real.pi * c / 8) = Circle.exp (2 * Real.pi * (c + 8) / 8) := by
      rw [← Circle.periodic_exp (2 * Real.pi * c / 8)]
      refine congrArg Circle.exp ?_
      ring
    by_cases h' : c + 8 ≤ 7
    · refine Or.inl ⟨⟨(7 - (c + 8)) / 6, by linarith, by linarith⟩, ?_⟩
      rw [hu']
      refine congrArg Circle.exp ?_
      simp only
      ring
    · rw [not_le] at h'
      refine Or.inr ⟨c + 8 - 7, ⟨by linarith, by linarith⟩, ?_⟩
      rw [hu']
      refine congrArg Circle.exp ?_
      ring

/-- A parametrisation of the small circle of a lone band which runs through the eight arcs of
`Surface.BandModel.holeChain8`, on the inner side of the band. -/
theorem apply_holeInner {δ : Circle → ℂ × ℝ} {i : Fin G}
    (hδ : ∀ (j : ℕ) (hj : j < 8) (s : unitInterval),
      δ (Circle.exp (2 * Real.pi * ((j : ℝ) + s) / 8)) =
        ((holeChain8 G i)[j]'(by rw [length_holeChain8]; exact hj)) s) (t : unitInterval) :
    δ (holeInner t) = bandH G i (0, t) := by
  obtain ⟨m, hm, s, hs⟩ := exists_subInterval_eq (by norm_num : 0 < 6) (unitInterval.symm t)
  have hst : ((m : ℝ) + s) / 6 = 1 - t := by
    have := coe_subInterval 6 m hm s
    rw [hs, unitInterval.coe_symm_eq] at this
    rw [this]
    norm_num
  have hang : (7 - 6 * (t : ℝ)) = ((m + 1 : ℕ) : ℝ) + s := by
    push_cast
    linarith
  rw [holeInner, hang, hδ (m + 1) (by omega) s, holeChain8_getElem_succ i hm s, hs,
    unitInterval.symm_symm]

/-- A parametrisation of the small circle of a lone band which runs through the eight arcs of
`Surface.BandModel.holeChain8`, on the unit circle. -/
theorem apply_holeRim {δ : Circle → ℂ × ℝ} {i : Fin G}
    (hδ : ∀ (j : ℕ) (hj : j < 8) (s : unitInterval),
      δ (Circle.exp (2 * Real.pi * ((j : ℝ) + s) / 8)) =
        ((holeChain8 G i)[j]'(by rw [length_holeChain8]; exact hj)) s) {x : ℝ}
    (hx : x ∈ Icc (0 : ℝ) 2) : δ (holeRim x) = rimPoint G i x := by
  rcases le_total x 1 with h1 | h1
  · have := hδ 7 (by norm_num) ⟨x, hx.1, h1⟩
    rw [holeChain8_getElem_seven] at this
    simpa [holeRim] using this
  · have := hδ 0 (by norm_num) ⟨x - 1, by linarith, by linarith [hx.2]⟩
    rw [holeChain8_getElem_zero] at this
    simp only [Nat.cast_zero, zero_add, add_sub_cancel] at this
    rw [← this, holeRim, ← Circle.periodic_exp (2 * Real.pi * (x - 1) / 8)]
    refine congrArg δ (congrArg Circle.exp ?_)
    ring

/-! ### The bands of the model of a gluing -/

variable {g a b d : ℕ} {sg : Fin b → Bool}

/-- A point of a band of the disc with bands lies on the disc exactly when it lies on the side
`t = 0` or `t = 1` of the band. -/
theorem loneBand_mem_range_disc_iff {g n : ℕ} (x : (Fin g ⊕ Fin g) ⊕ Fin n)
    (z : unitInterval × unitInterval) :
    loneBand g n x z ∈ range disc ↔ z.2 = 0 ∨ z.2 = 1 := by
  constructor
  · intro hz
    have hmem : loneBand g n x z ∈ range (loneBand g n x) ∩ range disc := ⟨mem_range_self z, hz⟩
    rw [range_loneBand_inter_range_disc] at hmem
    obtain ⟨z', hz', he⟩ := hmem
    rwa [← injective_loneBand g n x he]
  · intro hz
    have hmem : loneBand g n x z ∈ range (loneBand g n x) ∩ range disc := by
      rw [range_loneBand_inter_range_disc]
      exact mem_image_of_mem _ hz
    exact hmem.2

/-- A band of the model of a gluing is a band of the disc with bands, possibly run through
backwards. -/
theorem exists_gluedBand_eq (g : ℕ) (sg : Fin b → Bool)
    (j : (Fin g ⊕ Fin g) ⊕ GluingIndex a b d) :
    ∃ φ : unitInterval × unitInterval → unitInterval × unitInterval,
      (φ = id ∨ φ = flipSquare) ∧ ∀ z, gluedBand g sg j z =
        loneBand g (a + 2 * b + d) (Sum.map id (GluingIndex.equivFin a b d) j) (φ z) := by
  rcases j with x | κ
  · exact ⟨id, Or.inl rfl, fun z => rfl⟩
  · by_cases h : κ.isFlipped sg = true
    · refine ⟨flipSquare, Or.inr rfl, fun z => ?_⟩
      simp only [gluedBand, if_pos h]
      rfl
    · refine ⟨id, Or.inl rfl, fun z => ?_⟩
      simp only [gluedBand, if_neg h]
      rfl

/-- The bands of the model of a gluing lie in the model. -/
theorem gluedBand_mem_loneCarrier (g : ℕ) (sg : Fin b → Bool)
    (j : (Fin g ⊕ Fin g) ⊕ GluingIndex a b d) (z : unitInterval × unitInterval) :
    gluedBand g sg j z ∈ loneCarrier g (a + 2 * b + d) := by
  obtain ⟨φ, -, hφ⟩ := exists_gluedBand_eq g sg j
  rw [hφ]
  exact Or.inr (mem_iUnion.2 ⟨_, mem_range_self _⟩)

/-- The bands of the model of a gluing are embedded and pairwise disjoint. -/
theorem gluedBand_eq_gluedBand_iff {j j' : (Fin g ⊕ Fin g) ⊕ GluingIndex a b d}
    {z z' : unitInterval × unitInterval} :
    gluedBand g sg j z = gluedBand g sg j' z' ↔ j = j' ∧ z = z' := by
  refine ⟨fun h => ?_, fun h => by rw [h.1, h.2]⟩
  obtain ⟨φ, hφ, hj⟩ := exists_gluedBand_eq g sg j
  obtain ⟨φ', hφ', hj'⟩ := exists_gluedBand_eq g sg j'
  rw [hj, hj'] at h
  have hidx : Sum.map id (GluingIndex.equivFin a b d) j =
      Sum.map id (GluingIndex.equivFin a b d) j' := by
    by_contra hne
    exact disjoint_left.1 (disjoint_range_loneBand g _ hne) (mem_range_self (φ z))
      ⟨φ' z', h.symm⟩
  have hjj : j = j' :=
    Sum.map_injective.2 ⟨injective_id, (GluingIndex.equivFin a b d).injective⟩ hidx
  subst hjj
  have hφφ : φ' = φ := by
    funext w
    exact injective_loneBand g _ _ ((hj' w).symm.trans (hj w))
  subst hφφ
  have hinj : Injective φ' := by
    rcases hφ with rfl | rfl
    · exact injective_id
    · intro p p' hpp
      have h1 : (flipSquare p).1 = (flipSquare p').1 := congrArg Prod.fst hpp
      have h2 : (flipSquare p).2 = (flipSquare p').2 := congrArg Prod.snd hpp
      exact Prod.ext h1 (unitInterval.symm_bijective.injective h2)
  exact ⟨rfl, hinj (injective_loneBand g _ _ h)⟩

/-- A point of a band of the model of a gluing lies on the disc exactly when it lies on the
side `t = 0` or `t = 1` of the band. -/
theorem gluedBand_mem_range_disc_iff {j : (Fin g ⊕ Fin g) ⊕ GluingIndex a b d}
    {z : unitInterval × unitInterval} :
    gluedBand g sg j z ∈ range disc ↔ z.2 = 0 ∨ z.2 = 1 := by
  obtain ⟨φ, hφ, hj⟩ := exists_gluedBand_eq g sg j
  rw [hj, loneBand_mem_range_disc_iff]
  rcases hφ with rfl | rfl
  · rfl
  · show unitInterval.symm z.2 = 0 ∨ unitInterval.symm z.2 = 1 ↔ _
    rw [unitInterval.symm_eq_zero, unitInterval.symm_eq_one, or_comm]

/-- A point of the small circle of a lone band strictly between the two sides of the band lies
on no band of the model of a gluing. -/
theorem gluedBand_ne_rimPoint (k : Fin (a + 2 * b + d)) {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 2)
    (j : (Fin g ⊕ Fin g) ⊕ GluingIndex a b d) (z : unitInterval × unitInterval) :
    gluedBand g sg j z ≠ rimPoint (g + (a + 2 * b + d)) (Fin.natAdd g k) x := by
  obtain ⟨φ, -, hj⟩ := exists_gluedBand_eq g sg j
  rw [hj]
  exact loneBand_ne_rimPoint k hx _ _

end BandModel

end Surface
