/-
The coloured points of the standard expression of a coupon, leg by leg.
-/
import Canon.Lemmas.LatticeConjectures.Skein.Proofs.Spanning.BandBox
import Canon.Lemmas.RibbonDiagram.CouponDiagram
import Canon.Lemmas.RibbonGraph.Stacks
import Canon.Lemmas.StandardForms.SkeinBaseChange.Proofs.Recolour.Legs

/-!
# The standard points of a coupon

The standard expression of a coupon, continued below and above the cube, consists of one coloured
line for each leg: the standard leg, at all heights on the outer side of the square.

## Main definitions

* `StandardForms.SkeinBaseChange.legTangent`: the velocity of a standard leg.
* `StandardForms.SkeinBaseChange.legLine`: the coloured points of a standard leg at a height.

## Main results

* `StandardForms.SkeinBaseChange.mem_standardPoints_iff`: the standard points.
-/

open CategoryTheory MonoidalCategory Set Filter RibbonGraphB RibbonDiagramB
open LatticeConjectures.Skein
open scoped ContDiff Topology

universe v u

noncomputable section

namespace StandardForms.SkeinBaseChange

variable {C : Type u}

/-- The velocity of a standard leg, run through upwards at unit speed. -/
def legTangent (top : Bool) (y t : ℝ) : ℝ × ℝ × ℝ :=
  (0, deriv (standardLeg top y) t, 1)

/-- The coloured points of the standard leg over `y` at the height `t`, for a signed colour. -/
def legLine (top : Bool) (y : ℝ) (a : C × Bool) (t : ℝ) :
    Set ((ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × C) :=
  {z | ∃ x > (0 : ℝ), ∃ b > (0 : ℝ), ∃ k : ℝ,
    z = ((1 / 2, standardLeg top y t, t), (x * outward a.2) • legTangent top y t,
      b • ((1 : ℝ), (0 : ℝ), (0 : ℝ)) + k • legTangent top y t, a.1)}

/-- The standard place of a leg is the place of the bracketed row. -/
theorem legColumn_eq_laneY : ∀ n i : ℕ, legColumn n i = laneY n i
  | 0, i => by simp [legColumn, listPlace, laneY]
  | 1, i => by simp [legColumn, listPlace, laneY]
  | n + 2, 0 => by
    simp [legColumn, listPlace, laneY, Block.lHalf, Block.app_rect]
    norm_num
  | n + 2, i + 1 => by
    have h := legColumn_eq_laneY (n + 1) i
    simp only [legColumn] at h
    simp only [legColumn, listPlace, laneY, Block.app_comp, Block.rHalf, Block.app_rect]
    linarith

/-- Where a standard leg is vertical its velocity is the unit vertical vector. -/
theorem legTangent_vertical (top : Bool) (y : ℝ) {t : ℝ}
    (h : if top then 17 / 36 < t else t < 5 / 18) : legTangent top y t = (0, 0, 1) := by
  have hev : standardLeg top y =ᶠ[𝓝 t] fun _ => y := by
    cases top
    · simp only [Bool.false_eq_true, if_false] at h
      filter_upwards [Iio_mem_nhds h] with u hu
      exact standardLeg_vertical false y (by simpa using le_of_lt hu)
    · simp only [if_true] at h
      filter_upwards [Ioi_mem_nhds h] with u hu
      exact standardLeg_vertical true y (by simpa using le_of_lt hu)
  rw [legTangent, hev.deriv_eq, deriv_const]

variable [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

omit [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] in
/-- Where the legs are vertical, the lines over a row are the standard legs. -/
theorem mem_column_listRow_iff (l : List (C × Bool)) (top : Bool)
    {z : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × C}
    (hz : if top then 17 / 36 < z.1.2.2 else z.1.2.2 < 5 / 18) :
    z ∈ (boundary (listRow l)).column ↔
      ∃ i : Fin l.length, z ∈ legLine top (legColumn l.length i) (l.get i) z.1.2.2 := by
  have hmem : ∀ a, a ∈ (boundary (listRow l)).pts ↔
      ∃ i : Fin l.length, a = ((1 / 2, laneY l.length i), (1, 0), (l.get i).1, (l.get i).2) := by
    intro a
    have h := mem_boundary_listRow_ofFn (a := a) l.get
    rwa [List.ofFn_get] at h
  have hY : ∀ y, standardLeg top y z.1.2.2 = y := fun y => standardLeg_vertical top y (by
    cases top
    · simp only [Bool.false_eq_true, if_false] at hz ⊢; exact hz.le
    · simp only [if_true] at hz ⊢; exact hz.le)
  obtain ⟨⟨p1, p2, p3⟩, ⟨v1, v2, v3⟩, ⟨n1, n2, n3⟩, col⟩ := z
  simp only [legLine, mem_ofPred_eq, legTangent_vertical top _ hz, hY, legColumn_eq_laneY,
    Prod.smul_mk, smul_eq_mul, mul_zero, mul_one, Prod.mk_add_mk, add_zero, zero_add, Prod.mk.injEq]
  constructor
  · rintro ⟨a, ha, x, hx, y, hy, e1, e2, e3, e4, e5, e6, e7, e8⟩
    obtain ⟨i, rfl⟩ := (hmem a).1 ha
    dsimp only at e1 e2 e3 e4 e5 e6 e7 e8
    exact ⟨i, x, hx, y, hy, n3, ⟨e1, e2, trivial⟩, ⟨e3, e4, e5⟩,
      ⟨by rw [e6, mul_one], by rw [e7, mul_zero], rfl⟩, e8⟩
  · rintro ⟨i, x, hx, y, hy, k, ⟨e1, e2, -⟩, ⟨e3, e4, e5⟩, ⟨e6, e7, -⟩, e8⟩
    exact ⟨_, (hmem _).2 ⟨i, rfl⟩, x, hx, y, hy, e1, e2, e3, e4, e5, by simpa using e6,
      by simpa using e7, e8⟩

omit [MonoidalCategory C] [RightRigidCategory C] in
/-- Lines retracted into a half of the cube are the lines over the retracted heights. -/
theorem mem_map_squeeze_iff {F : Figure C} {A : Boundary C} {a b : ℝ}
    (hF : ∀ w, w ∈ F.1 ↔ w ∈ A.column ∧ w.1.2.2 ∈ Icc a b) (side : Bool)
    (z : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × C) :
    z ∈ (F.map (squeeze side)).1 ↔
      z ∈ A.column ∧ z.1.2.2 ∈ Icc ((level side + a) / 2) ((level side + b) / 2) := by
  simp only [Figure.map, fderiv_squeeze, mem_image]
  obtain ⟨⟨p1, p2, p3⟩, ⟨v1, v2, v3⟩, ⟨n1, n2, n3⟩, col⟩ := z
  constructor
  · rintro ⟨w, hw, he⟩
    obtain ⟨⟨c, hc, x, hx, y, hy, e1, e2, e3, e4, e5, e6, e7, e8⟩, h⟩ := (hF w).1 hw
    simp only [RibbonGraphB.squeeze, squeezeL_apply, Prod.mk.injEq] at he
    obtain ⟨⟨rfl, rfl, rfl⟩, ⟨rfl, rfl, rfl⟩, ⟨rfl, rfl, rfl⟩, rfl⟩ := he
    refine ⟨⟨c, hc, x / 2, half_pos hx, y, hy, e1, e2, e3, e4, ?_, e6, e7, e8⟩, ?_, ?_⟩
    · show w.2.1.2.2 / 2 = _
      rw [e5]; ring
    · show (level side + a) / 2 ≤ (level side + w.1.2.2) / 2
      linarith [h.1]
    · show (level side + w.1.2.2) / 2 ≤ (level side + b) / 2
      linarith [h.2]
  · rintro ⟨⟨c, hc, x, hx, y, hy, e1, e2, e3, e4, e5, e6, e7, e8⟩, h1, h2⟩
    dsimp only at h1 h2 e1 e2 e3 e4 e5 e6 e7 e8
    refine ⟨((p1, p2, 2 * p3 - level side), (v1, v2, 2 * v3), (n1, n2, 2 * n3), col),
      (hF _).2 ⟨⟨c, hc, 2 * x, by linarith, y, hy, e1, e2, e3, e4, ?_, e6, e7, e8⟩, ?_, ?_⟩, ?_⟩
    · show 2 * v3 = _
      rw [e5]; ring
    · show a ≤ 2 * p3 - level side
      linarith
    · show 2 * p3 - level side ≤ b
      linarith
    · simp [RibbonGraphB.squeeze, squeezeL_apply]

/-- The curves of the legs of the coupon, retracted to their heights in the standard
expression. -/
theorem squeeze_leg (top : Bool) (y s : ℝ) :
    squeeze false (squeeze true (RibbonDiagramB.leg top y s)) =
      (1 / 2, standardLeg top y ((if top then 5 / 12 else 1 / 4) + s / 12),
        (if top then 5 / 12 else 1 / 4) + s / 12) := by
  cases top <;>
    simp only [RibbonGraphB.squeeze, RibbonDiagramB.leg, standardLeg, level, Bool.false_eq_true,
      if_false, if_true]
  · refine Prod.ext rfl (Prod.ext ?_ ?_)
    · dsimp only
      rw [show (12 : ℝ) * (1 / 4 + s / 12) - 3 = s by ring]
    · dsimp only
      ring
  · refine Prod.ext rfl (Prod.ext ?_ ?_)
    · dsimp only
      rw [show (12 : ℝ) * (5 / 12 + s / 12) - 5 = s by ring]
    · dsimp only
      ring

omit [MonoidalCategory C] [RightRigidCategory C] in
/-- The leg of the coupon at a place, retracted to its heights in the standard expression, is a
part of a standard leg. -/
theorem mem_map_legFigure_iff (top : Bool) (m : Block) (a : C × Bool)
    (z : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × C) :
    z ∈ (((legFigure top m a).map (squeeze true)).map (squeeze false)).1 ↔
      z ∈ legLine top (m.app (1 / 2, 1 / 2)).2 a z.1.2.2 ∧
        z.1.2.2 ∈ (if top then Icc (5 / 12 : ℝ) (1 / 2) else Icc (1 / 4) (1 / 3)) := by
  set y := (m.app (1 / 2, 1 / 2)).2 with hy
  set t₀ : ℝ := if top then 5 / 12 else 1 / 4 with ht₀
  have hd : ∀ s, squeezeL (squeezeL (deriv (RibbonDiagramB.leg top y) s)) =
      (1 / 12 : ℝ) • legTangent top y (t₀ + s / 12) := by
    intro s
    have h1 := hasDerivAt_squeeze_comp false (hasDerivAt_squeeze_comp true
      (((contDiff_leg top y).differentiable (by simp)) s).hasDerivAt)
    have hh : HasDerivAt (fun s : ℝ => t₀ + s / 12) (1 / 12) s :=
      ((hasDerivAt_id s).div_const 12).const_add t₀
    have h2 := (hasDerivAt_const s (1 / 2 : ℝ)).prodMk
      ((((contDiff_standardLeg top y).differentiable (by simp) _).hasDerivAt.comp s hh).prodMk hh)
    have he : (fun s => squeeze false (squeeze true (RibbonDiagramB.leg top y s))) =
        fun s => ((1 / 2 : ℝ), standardLeg top y (t₀ + s / 12), t₀ + s / 12) :=
      funext fun s => squeeze_leg top y s
    rw [he] at h1
    rw [h1.unique h2]
    simp [legTangent, mul_comm]
  have hrange : (if top then Icc (5 / 12 : ℝ) (1 / 2) else Icc (1 / 4) (1 / 3)) =
      Icc t₀ (t₀ + 1 / 12) := by
    rw [ht₀]; cases top <;> norm_num
  rw [hrange]
  simp only [Figure.map, legFigure, fderiv_squeeze, mem_image, ← hy]
  constructor
  · rintro ⟨_, ⟨_, ⟨s, hs, x, hx, b, hb, k, rfl⟩, rfl⟩, rfl⟩
    simp only [squeeze_leg, ← ht₀, map_add, map_smul, hd, smul_smul]
    refine ⟨⟨x * (1 / 12), by positivity, b, hb, k * (1 / 12), ?_⟩, ?_, ?_⟩
    · simp only [squeezeL_apply, zero_div]
      rw [show x * outward a.2 * (1 / 12) = x * (1 / 12) * outward a.2 by ring]
    · linarith [hs.1]
    · linarith [hs.2]
  · rintro ⟨⟨x, hx, b, hb, k, hz⟩, h1, h2⟩
    obtain ⟨s, hs, hst⟩ : ∃ s ∈ Icc (0 : ℝ) 1, z.1.2.2 = t₀ + s / 12 :=
      ⟨12 * (z.1.2.2 - t₀), ⟨by linarith, by linarith⟩, by ring⟩
    refine ⟨_, ⟨_, ⟨s, hs, 12 * x, by linarith, b, hb, 12 * k, rfl⟩, rfl⟩, ?_⟩
    simp only [squeeze_leg, ← ht₀, map_add, map_smul, hd, smul_smul]
    rw [hz, hst]
    simp only [squeezeL_apply, zero_div]
    rw [show 12 * x * outward a.2 * (1 / 12) = x * outward a.2 by ring,
      show 12 * k * (1 / 12) = k by ring]

omit [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] in
/-- The union of the legs of a coupon over a row, leg by leg. -/
theorem exists_mem_zip_listRow_iff (l : List (C × Bool)) {P : ℝ → C × Bool → Prop} :
    (∃ z ∈ (places (listRow l)).zip (ends (listRow l)), P (z.1.app (1 / 2, 1 / 2)).2 z.2) ↔
      ∃ i : Fin l.length, P (legColumn l.length i) (l.get i) := by
  have hlen : (places (listRow l)).length = l.length := by
    rw [length_places, ends_listRow]
  have hy : ∀ i (h : i < (places (listRow l)).length),
      ((places (listRow l))[i].app (1 / 2, 1 / 2)).2 = legColumn l.length i := fun i h => by
    have e := List.getElem_of_eq (map_places_listRow l) (i := i) (by simpa using h)
    simpa [legColumn_eq_laneY] using e
  simp only [List.get_eq_getElem, Fin.exists_iff]
  constructor
  · rintro ⟨z, hz, hP⟩
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hz
    simp only [List.getElem_zip, hy, ends_listRow] at hP
    exact ⟨i, by simpa [ends_listRow, hlen] using hi, hP⟩
  · rintro ⟨i, hi, hP⟩
    refine ⟨_, List.getElem_mem (show i < ((places (listRow l)).zip (ends (listRow l))).length by
      simp [ends_listRow, hlen, hi]), ?_⟩
    simpa only [List.getElem_zip, hy, ends_listRow] using hP

omit [MonoidalCategory C] [RightRigidCategory C] in
/-- The legs over a row, retracted to their heights in the standard expression. -/
theorem mem_map_legs_iff (top : Bool) (l : List (C × Bool))
    (z : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × C) :
    z ∈ (((⨆ p ∈ (places (listRow l)).zip (ends (listRow l)),
        legFigure top p.1 p.2).map (squeeze true)).map (squeeze false)).1 ↔
      ∃ i : Fin l.length, z ∈ legLine top (legColumn l.length i) (l.get i) z.1.2.2 ∧
        z.1.2.2 ∈ (if top then Icc (5 / 12 : ℝ) (1 / 2) else Icc (1 / 4) (1 / 3)) := by
  rw [← exists_mem_zip_listRow_iff l (P := fun y a => z ∈ legLine top y a z.1.2.2 ∧
    z.1.2.2 ∈ (if top then Icc (5 / 12 : ℝ) (1 / 2) else Icc (1 / 4) (1 / 3)))]
  simp only [← mem_map_legFigure_iff top]
  simp only [Figure.map, Prod.fst_iSup, iSup_eq_iUnion, image_iUnion, mem_iUnion, exists_prop]

/-- **The standard points of a coupon** are its standard legs, each on the outer side of the
square. -/
theorem mem_standardPoints_iff (S : Shape C) (c : Fin S.graph.coupons)
    (z : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × C) :
    z ∈ standardPoints S c ↔ ∃ top, ∃ i : Fin (S.graph.legs c top).length,
      z ∈ legLine top (legColumn (S.graph.legs c top).length i)
        (legLetter S top ((S.graph.legs c top).get i)) z.1.2.2 ∧
      0 ≤ outward top * (z.1.2.2 - legStart top) := by
  have hlist : ∀ top (P : ℕ → C × Bool → Prop),
      (∃ i : Fin ((S.graph.legs c top).map (legLetter S top)).length,
        P i (((S.graph.legs c top).map (legLetter S top)).get i)) ↔
      ∃ i : Fin (S.graph.legs c top).length,
        P i (legLetter S top ((S.graph.legs c top).get i)) := fun top P => by
    simp only [List.get_eq_getElem, List.getElem_map, Fin.exists_iff, List.length_map]
  have hcyl : ∀ A : Boundary C, ∀ w, w ∈ A.cylinder.1 ↔ w ∈ A.column ∧ w.1.2.2 ∈ Icc (0 : ℝ) 1 :=
    fun A w => (A.mem_cylinder_iff w).trans and_comm
  simp only [standardPoints, standardCoupon, RibbonDiagramB.figure, Figure.map, Prod.fst_sup,
    sup_eq_union, image_union, mem_union, image_empty, mem_empty_iff_false, or_false,
    mem_ofPred_eq]
  have hmap : ∀ (F : Figure C) (f : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ), (fun w : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) ×
      (ℝ × ℝ × ℝ) × C => (f w.1, fderiv ℝ f w.1 w.2.1, fderiv ℝ f w.1 w.2.2.1, w.2.2.2)) '' F.1 =
      (F.map f).1 := fun F f => rfl
  simp only [hmap]
  simp only [legsRow]
  rw [mem_map_squeeze_iff (mem_map_squeeze_iff (hcyl _) false) false z,
    mem_map_squeeze_iff (mem_map_squeeze_iff (hcyl _) false) true z,
    mem_map_squeeze_iff (mem_map_squeeze_iff (hcyl _) true) true z,
    mem_map_legs_iff false, mem_map_legs_iff true]
  simp only [level, if_true, Bool.false_eq_true, if_false, mem_Icc, Bool.exists_bool,
    outward, legStart, List.length_map]
  norm_num
  have hb : ∀ h : z.1.2.2 < 5 / 18, _ := fun h => mem_column_listRow_iff
    ((S.graph.legs c false).map (legLetter S false)) false (z := z) (by simpa using h)
  have ht : ∀ h : 17 / 36 < z.1.2.2, _ := fun h => mem_column_listRow_iff
    ((S.graph.legs c true).map (legLetter S true)) true (z := z) (by simpa using h)
  simp only [List.length_map] at hb ht
  have hb' : ∀ h : z.1.2.2 < 5 / 18, _ := fun h => (hb h).trans
    (hlist false fun i a => z ∈ legLine false (legColumn _ i) a z.1.2.2)
  have ht' : ∀ h : 17 / 36 < z.1.2.2, _ := fun h => (ht h).trans
    (hlist true fun i a => z ∈ legLine true (legColumn _ i) a z.1.2.2)
  constructor
  · rintro (((⟨h, h1, h2⟩ | ⟨hi, h1, h2⟩ | ⟨hi, h1, h2⟩) | (⟨h, h1, h2⟩ | ⟨h, h1, h2⟩)) |
      (⟨h, h1⟩ | ⟨h, h1⟩))
    · exact .inl ⟨(hb' (by linarith)).1 h, by linarith⟩
    · exact .inl ⟨hi.imp' (Fin.cast (List.length_map _)) fun _ h => h, h2⟩
    · exact .inr ⟨hi.imp' (Fin.cast (List.length_map _)) fun _ h => h, h1⟩
    · exact .inr ⟨(ht' (by linarith)).1 h, by linarith⟩
    · exact .inr ⟨(ht' (by linarith)).1 h, by linarith⟩
    · exact .inl ⟨(hb' (by linarith)).1 h, by linarith⟩
    · exact .inr ⟨(ht' (by linarith)).1 h, by linarith⟩
  · rintro (⟨hi, h1⟩ | ⟨hi, h1⟩)
    · rcases le_or_gt z.1.2.2 0 with h0 | h0
      · exact .inr (.inl ⟨(hb' (by linarith)).2 hi, h0⟩)
      · rcases le_or_gt z.1.2.2 (1 / 4) with h4 | h4
        · exact .inl (.inl (.inl ⟨(hb' (by linarith)).2 hi, h0.le, h4⟩))
        · exact .inl (.inl (.inr (.inl
            ⟨hi.imp' (Fin.cast (List.length_map _).symm) fun _ h => h, h4.le, h1⟩)))
    · rcases le_or_gt 1 z.1.2.2 with h0 | h0
      · exact .inr (.inr ⟨(ht' (by linarith)).2 hi, h0⟩)
      · rcases le_or_gt z.1.2.2 (1 / 2) with h4 | h4
        · exact .inl (.inl (.inr (.inr
            ⟨hi.imp' (Fin.cast (List.length_map _).symm) fun _ h => h, h1, h4⟩)))
        · rcases le_or_gt z.1.2.2 (3 / 4) with h5 | h5
          · exact .inl (.inr (.inl ⟨(ht' (by linarith)).2 hi, h4.le, h5⟩))
          · exact .inl (.inr (.inr ⟨(ht' (by linarith)).2 hi, h5.le, h0.le⟩))

end StandardForms.SkeinBaseChange

end
