/-
The polygon model of the closed surface of genus `g` is of type `(g, 0, 0)`.
-/
import Canon.Lemmas.StableMappingClass.Moduli.PolygonModel.Normal
import Canon.Lemmas.RiemannSurface.PolygonSphere
import Canon.Lemmas.Surface.ClosedTypes.FoldedSphere
import Canon.Lemmas.Surface.LoneBandNormalForm
import Canon.Lemmas.Surface.PolygonHausdorff
import Canon.Lemmas.Surface.TorusType
import Canon.Lemmas.RiemannSurface.SphereGenus

/-!
# The polygon model is a closed surface of genus `g`

The `4 g`-gon `Canon.Skein.ClosedSurface g` and the standard surface of genus `g`, written as the
disc with `2 g` crossed bands closed by a cap, are both quotients of the cap, the band cells and
the sector cells, with the same fibres: both sides have the same normal forms.  Hence they are
homeomorphic.

## Main results

* `isOfType_closedSurface`: the polygon model is a closed surface of genus `g`.
-/

open Set Metric Topology Function
open Canon.Skein (Disc polygonCode polygonEdgeCode ClosedSurface)
open Surface (squareRight squareLeft)
open Surface.BandModel

noncomputable section

namespace StableMappingClass.Moduli.PolygonModel

variable {g : ℕ}

/-- The code at the rim, by the side and the place on it. -/
theorem polygonEdgeCode_polar (hg : 0 < g) {θ f : ℝ} {k : ℕ} (hk : k < 4 * g)
    (hf : f ∈ Ico (0 : ℝ) 1) {n : ℤ} (hθ : θ = 2 * (k + f) + n * (8 * g)) :
    polygonEdgeCode g (polar g θ 1) =
      if f = 0 then none else some (k / 4, k % 2 == 1, if k % 4 < 2 then f else 1 - f) := by
  rw [hθ, polar_add_turn hg]
  have hz : polar g (2 * ((k : ℝ) + f)) 1 =
      Circle.exp (2 * Real.pi * (((k : ℝ) + f) / (4 * g))) := by
    rw [polar, Complex.ofReal_one, one_mul]
    congr 2
    simp only [step]
    ring
  have hu := Surface.polygonParam_circleExp hg (u := (k : ℝ) + f)
    (add_nonneg (Nat.cast_nonneg _) hf.1)
    (by have : (k : ℝ) + 1 ≤ 4 * g := by exact_mod_cast hk
        linarith [hf.2])
  have hfract : Int.fract ((k : ℝ) + f) = f := by
    rw [Int.fract_natCast_add, Int.fract_eq_self.2 hf]
  have hfloor : ⌊(k : ℝ) + f⌋₊ = k := by
    rw [Nat.floor_eq_iff (add_nonneg (Nat.cast_nonneg _) hf.1)]
    constructor <;> linarith [hf.1, hf.2]
  rw [hz]
  simp only [polygonEdgeCode, hu, hfract, hfloor]

/-- A point of the annulus of the polygon. -/
def cellPoint (g : ℕ) (θ : ℝ) (l : unitInterval) : Disc :=
  ⟨polar g θ ((1 + l) / 2), mem_closedBall_zero_iff.2 (by
    rw [norm_polar, abs_of_nonneg (by linarith [l.2.1])]
    linarith [l.2.2])⟩

/-- The code of a point off the rim. -/
theorem polygonCode_cellPoint_of_lt (θ : ℝ) {l : unitInterval} (hl : (l : ℝ) < 1) :
    polygonCode g (cellPoint g θ l) = .inl (polar g θ ((1 + l) / 2)) :=
  if_pos (by
    rw [cellPoint, norm_polar, abs_of_nonneg
        (div_nonneg (add_nonneg zero_le_one l.2.1) zero_le_two)]
    linarith)

/-- The code of a point on the rim. -/
theorem polygonCode_cellPoint_one (θ : ℝ) :
    polygonCode g (cellPoint g θ 1) = .inr (polygonEdgeCode g (polar g θ 1)) := by
  rw [polygonCode, if_neg (by simp [cellPoint, norm_polar])]
  congr 2
  simp [cellPoint]

/-- A whole turn changes nothing. -/
theorem cellPoint_congr (hg : 0 < g) {θ θ' : ℝ} (n : ℤ) (h : θ = θ' + n * (8 * g))
    (l : unitInterval) : cellPoint g θ l = cellPoint g θ' l :=
  Subtype.ext (by simp [cellPoint, h, polar_add_turn hg])

/-- Every point of a sector cell has a normal form. -/
theorem exists_normal_sector (hg : 0 < g) (d : Side g) {a : ℝ} (ha : a ∈ Icc (-1) 1)
    (l : unitInterval) : ∃ N : Normal g,
      polygonCode g (cellPoint g (sectorTurn d a) l) = N.code ∧
        N.point = (sectorCell d a l, 0) := by
  rcases lt_or_eq_of_le l.2.2 with hl | hl
  · exact ⟨.sector d a l ha ⟨l.2.1, hl⟩, polygonCode_cellPoint_of_lt _ hl, rfl⟩
  obtain rfl : l = 1 := Subtype.ext hl
  rw [polygonCode_cellPoint_one]
  rcases lt_trichotomy a 0 with h | rfl | h
  · obtain ⟨i, r⟩ := d
    refine ⟨.radial (i, arcPlace r) (-a) ⟨by linarith, neg_le.2 ha.1⟩, ?_, ?_⟩
    · rw [polygonEdgeCode_polar hg (sideIndex_lt (i, r)) (f := 1 + a / 4) (n := 0)
        ⟨by linarith [ha.1], by linarith⟩ (by simp [sectorTurn]; ring),
        if_neg (by linarith [ha.1])]
      have := i.isLt
      fin_cases r <;>
        simp [Normal.code, sideIndex, arcPlace, Nat.add_mod, Nat.mul_mod] <;>
        (try constructor) <;> first | omega | ring
    · simp only [Normal.point, sectorCell, sectorRadius, sectorShift, abs_of_neg h]
      norm_num
      congr 1
      rw [show a * 2 / -(2 * a) = -1 by field_simp [h.ne]]
      simp [sectorAngle]
      ring
  · refine ⟨.centre, ?_, ?_⟩
    · have hd := sideIndex_lt d
      rcases Nat.lt_or_ge (sideIndex d + 1) (4 * g) with hlt | hge
      · rw [polygonEdgeCode_polar hg hlt (f := 0) (n := 0) ⟨le_rfl, zero_lt_one⟩
          (by simp [sectorTurn]; ring), if_pos rfl]
        rfl
      · have he : (sideIndex d : ℝ) + 1 = 4 * g := by
          exact_mod_cast (show sideIndex d + 1 = 4 * g by omega)
        rw [polygonEdgeCode_polar hg (k := 0) (by omega) (f := 0) (n := 1)
          ⟨le_rfl, zero_lt_one⟩ (by simp [sectorTurn]; linarith), if_pos rfl]
        rfl
    · simp [Normal.point, sectorCell, sectorRadius, polar]
  · have hinj : Injective (prevSide (g := g)) := fun p q hpq => by
      obtain ⟨n, hn⟩ := sideIndex_prevSide p
      obtain ⟨m, hm⟩ := sideIndex_prevSide q
      rw [hpq] at hn
      have h1 := sideIndex_lt p
      have h2 := sideIndex_lt q
      have e : (sideIndex p : ℤ) - sideIndex q = (n - m) * (4 * g) := by rw [hn, hm]; ring
      have : n - m = 0 := by
        by_contra hne
        rcases lt_or_gt_of_ne hne with hneg | hpos <;> nlinarith
      rw [this, zero_mul] at e
      exact sideIndex_injective (by omega)
    obtain ⟨d, rfl⟩ := Finite.surjective_of_injective hinj d
    obtain ⟨i, r⟩ := d
    refine ⟨.radial (i, ![0, 3, 2, 1] r) a ⟨h, ha.2⟩, ?_, ?_⟩
    · obtain ⟨n, hn⟩ := sideIndex_prevSide (i, r)
      have hn' : (sideIndex (i, r) : ℝ) = sideIndex (prevSide (i, r)) + 1 + n * (4 * g) := by
        exact_mod_cast hn
      rw [polygonEdgeCode_polar hg (sideIndex_lt (i, r)) (f := a / 4) (n := -n)
        ⟨div_nonneg h.le (by norm_num), (div_lt_iff₀ zero_lt_four).2 (ha.2.trans_lt (by norm_num))⟩
            (by simp [sectorTurn, hn']; ring),
        if_neg (by linarith)]
      have := i.isLt
      fin_cases r <;>
        simp [Normal.code, sideIndex, Nat.add_mod, Nat.mul_mod] <;>
        omega
    · simp only [Normal.point, sectorCell, sectorRadius, sectorShift, abs_of_pos h]
      norm_num
      rw [show a * 2 / (2 * a) = 1 by field_simp [h.ne']]
      fin_cases r
      · show _ = polar g (sectorAngle (prevSide (i, (0 : Fin 4))) + 1) a
        rw [← polar_add_turn hg (sectorAngle (prevSide (i, (0 : Fin 4))) + 1) a
          (if (i : ℕ) = 0 then -1 else 0)]
        congr 1
        rcases i with ⟨_ | j, hj⟩ <;>
          simp [prevSide, sectorAngle, sideIndex, arcPlace, Nat.cast_sub (by omega : 1 ≤ g)] <;>
          ring
      all_goals
        congr 1
        simp [prevSide, sectorAngle, sideIndex, arcPlace]
        ring

/-- Every point of a band cell has a normal form. -/
theorem exists_normal_band (hg : 0 < g) (d : Side g) (t l : unitInterval) : ∃ N : Normal g,
    polygonCode g (cellPoint g (bandTurn d t) l) = N.code ∧ N.point = bandCell d t l := by
  rcases eq_or_ne t 0 with rfl | h0
  · obtain ⟨n, hn⟩ := sideIndex_prevSide d
    have hn' : (sideIndex d : ℝ) = sideIndex (prevSide d) + 1 + n * (4 * g) := by
      exact_mod_cast hn
    rw [bandCell_zero hg, cellPoint_congr hg n (θ' := sectorTurn (prevSide d) 1)
      (by simp [bandTurn, sectorTurn, hn']; ring)]
    exact exists_normal_sector hg _ (right_mem_Icc.2 (by norm_num)) l
  rcases eq_or_ne t 1 with rfl | h1
  · rw [bandCell_one, show bandTurn d (1 : unitInterval) = sectorTurn d (-1) by
      simp [bandTurn, sectorTurn]; ring]
    exact exists_normal_sector hg _ (left_mem_Icc.2 (by norm_num)) l
  have ht : (t : ℝ) ∈ Ioo 0 1 := ⟨lt_of_le_of_ne t.2.1 fun e => h0 (Subtype.ext e.symm),
    lt_of_le_of_ne t.2.2 fun e => h1 (Subtype.ext e)⟩
  rcases lt_or_eq_of_le l.2.2 with hl | hl
  · exact ⟨.band d t l ht hl, polygonCode_cellPoint_of_lt _ hl, rfl⟩
  obtain rfl : l = 1 := Subtype.ext hl
  obtain ⟨i, r⟩ := d
  have hσ : (unitInterval.symm t : ℝ) ∈ Ioo 0 1 := by
    simp [unitInterval.coe_symm_eq, ht.1, ht.2]
  have hm : unitInterval.symm (half 1) = half 1 := by
    ext; simp [half, unitInterval.coe_symm_eq]; norm_num
  rw [polygonCode_cellPoint_one,
    polygonEdgeCode_polar hg (sideIndex_lt (i, r)) (f := 1 / 4 + (t : ℝ) / 2) (n := 0)
      ⟨add_nonneg (by norm_num) (div_nonneg ht.1.le zero_le_two), by linarith [ht.2]⟩
          (by simp [bandTurn]; ring),
    if_neg (by linarith [ht.1])]
  have := i.isLt
  fin_cases r
  · refine ⟨.core (.inr i) t ht, ?_,
      by simp [Normal.point, bandCell, sideBand, sideSquare, hm, middle]⟩
    simp [Normal.code, sideIndex, Nat.mul_mod]
  · refine ⟨.core (.inl i) (unitInterval.symm t) hσ, ?_,
      by simp [Normal.point, bandCell, sideBand, sideSquare, middle]⟩
    simp [Normal.code, sideIndex, Nat.add_mod, Nat.mul_mod, unitInterval.coe_symm_eq]
    constructor <;> first | omega | ring
  · refine ⟨.core (.inr i) (unitInterval.symm t) hσ, ?_,
      by simp [Normal.point, bandCell, sideBand, sideSquare, middle]⟩
    simp [Normal.code, sideIndex, Nat.add_mod, Nat.mul_mod, unitInterval.coe_symm_eq]
    constructor <;> first | omega | ring
  · refine ⟨.core (.inl i) t ht, ?_,
      by simp [Normal.point, bandCell, sideBand, sideSquare, hm, middle]⟩
    simp [Normal.code, sideIndex, Nat.add_mod, Nat.mul_mod]
    constructor <;> first | omega | ring

/-- A normal form is a point of the disc with bands. -/
theorem Normal.point_mem (N : Normal g) : N.point ∈ loneCarrier g 0 := by
  have band : ∀ x p, bandMap (g := g) x p ∈ loneCarrier g 0 := fun x p =>
    Or.inr (mem_iUnion.2 ⟨_, p, rfl⟩)
  have flat : ∀ z : ℂ, ‖z‖ ≤ 1 → ((z, 0) : ℂ × ℝ) ∈ loneCarrier g 0 := fun z hz =>
    Or.inl ⟨⟨z, mem_closedBall_zero_iff.2 hz⟩, rfl⟩
  rcases N with ⟨d, t, l, ht, hl⟩ | ⟨d, a, l, ha, hl⟩ | _ | ⟨e, ρ, hρ⟩ | ⟨x, t, ht⟩
  · exact band _ _
  · refine flat _ ?_
    rw [sectorCell, norm_polar, abs_of_nonneg (Normal.sectorRadius_mem ha ⟨hl.1, hl.2.le⟩).1]
    exact (Normal.sectorRadius_mem ha ⟨hl.1, hl.2.le⟩).2
  · exact flat 0 (by simp)
  · refine flat _ ?_
    rw [norm_polar, abs_of_pos hρ.1]; exact hρ.2
  · exact band _ _

/-- The codes of the normal forms off the rim have modulus at least one half. -/
theorem Normal.le_norm_of_code_eq {N : Normal g} {w : ℂ} (h : N.code = .inl w) : 1 / 2 ≤ ‖w‖ := by
  rcases N with ⟨d, t, l, ht, hl⟩ | ⟨d, a, l, ha, hl⟩ | _ | ⟨e, ρ, hρ⟩ | ⟨x, t, ht⟩ <;>
    simp only [Normal.code, Sum.inl.injEq, reduceCtorEq] at h <;> subst h <;>
    rw [norm_polar, abs_of_nonneg]
  all_goals first | linarith [l.2.1] | linarith [hl.1]

/-- The chain of the boundary circle, arc by arc. -/
theorem getElem?_outerChain (i : Fin g) {j : ℕ} (hj : j < 8) :
    (outerChain g 0)[8 * (i : ℕ) + j]? = (handleChain g i)[j]? := by
  have key : ∀ {α : Type} (n : ℕ) (f : Fin n → List α), (∀ k, (f k).length = 8) → ∀ k : Fin n,
      ((List.finRange n).flatMap f)[8 * (k : ℕ) + j]? = (f k)[j]? := by
    intro α n
    induction n with
    | zero => exact fun _ _ k => k.elim0
    | succ n ih =>
      intro f hf k
      rw [List.finRange_succ, List.flatMap_cons, List.flatMap_map]
      induction k using Fin.cases with
      | zero => rw [List.getElem?_append_left (by simp [hf, hj])]; simp
      | succ k =>
        rw [List.getElem?_append_right (by simp [hf]; omega), hf, Fin.val_succ,
          show 8 * ((k : ℕ) + 1) + j - 8 = 8 * (k : ℕ) + j by omega]
        exact ih (f ∘ Fin.succ) (fun k => hf k.succ) k
  have e : outerChain g 0 = (List.finRange g).flatMap (handleChain g) := by
    simp [outerChain]
  rw [e]
  exact key g (handleChain g) (fun _ => by simp [handleChain]) i

/-- The boundary circle has `8 g` arcs. -/
theorem length_outerChain_zero : (outerChain g 0).length = 8 * g := by
  simp [outerChain, handleChain, List.length_flatMap, mul_comm]

/-- The arcs of the boundary circle are the outer edges of the cells. -/
theorem exists_normal_chain (hg : 0 < g) {m : ℕ} (hm : m < 8 * g) (s : unitInterval) :
    ∃ N : Normal g, N.code = .inl (polar g ((m : ℝ) + s + 1 / 2) (1 / 2)) ∧
      N.point = ((outerChain g 0)[m]'(length_outerChain_zero ▸ hm)) s := by
  obtain ⟨d, q, hq, rfl⟩ : ∃ d : Side g, ∃ q < 2, m = 2 * sideIndex d + q := by
    obtain ⟨d, hd⟩ := exists_sideIndex_eq (g := g) (k := m / 2) (by omega)
    exact ⟨d, m % 2, by omega, by omega⟩
  have hget : ∀ v, (handleChain g d.1)[2 * (d.2 : ℕ) + q]? = some v →
      ((outerChain g 0)[2 * sideIndex d + q]'(length_outerChain_zero ▸ hm)) = v := by
    intro v hv
    have := d.2.isLt
    rw [← getElem?_outerChain d.1 (by omega), show 8 * (d.1 : ℕ) + (2 * (d.2 : ℕ) + q) =
      2 * sideIndex d + q by unfold sideIndex; ring] at hv
    exact (List.getElem?_eq_some_iff.1 hv).2
  obtain ⟨i, r⟩ := d
  interval_cases q
  · obtain ⟨N, hN, hN'⟩ := exists_normal_band hg (i, r) s 0
    rw [polygonCode_cellPoint_of_lt _ (by simp)] at hN
    refine ⟨N, hN.symm.trans ?_, ?_⟩
    · simp [bandTurn]; ring_nf
    rw [hN']
    fin_cases r <;> rw [hget _ rfl] <;>
      simp [bandCell, bandMap, loneBand, sideBand, sideSquare, half, squareRight, squareLeft]
  · obtain ⟨N, hN, hN'⟩ := exists_normal_sector hg (i, r) (a := 2 * (s : ℝ) - 1)
      ⟨by linarith [s.2.1], by linarith [s.2.2]⟩ 0
    rw [polygonCode_cellPoint_of_lt _ (by simp)] at hN
    refine ⟨N, hN.symm.trans ?_, ?_⟩
    · simp [sectorTurn]; ring_nf
    rw [hN']
    have harc : ∀ p : ℕ, p = 2 * (arcPlace r : ℕ) + 1 →
        (sectorCell (i, r) (2 * (s : ℝ) - 1) (0 : unitInterval), (0 : ℝ)) = arc g i p s := by
      rintro p rfl
      rw [arc_apply]
      congr 1
      simp [sectorCell, sectorRadius, sectorShift, polar, sectorAngle, sideIndex]
      ring_nf
    fin_cases r <;> rw [hget _ rfl] <;> exact harc _ rfl

/-- The sector cells are continuous. -/
theorem continuous_sectorCell (d : Side g) :
    Continuous fun p : Icc (-1 : ℝ) 1 × unitInterval => sectorCell d p.1 p.2 := by
  refine continuous_iff_continuousAt.2 fun p => ?_
  have hr : Continuous fun p : Icc (-1 : ℝ) 1 × unitInterval => sectorRadius p.1 p.2 := by
    unfold sectorRadius; fun_prop
  by_cases h : sectorRadius p.1 p.2 = 0
  · have h0 : sectorCell d p.1 p.2 = 0 := by simp [sectorCell, polar, h]
    rw [ContinuousAt, h0]
    refine squeeze_zero_norm (fun q => (norm_polar _ _).le) ?_
    have := (hr.continuousAt (x := p)).tendsto.abs
    simpa [h] using this
  · have hs : ContinuousAt (fun p : Icc (-1 : ℝ) 1 × unitInterval => sectorShift p.1 p.2) p :=
      ContinuousAt.div (by fun_prop) (hr.continuousAt.const_mul 2) (by simpa using h)
    unfold sectorCell polar
    exact (Complex.continuous_ofReal.continuousAt.comp hr.continuousAt).mul
      ((continuous_subtype_val.comp Circle.exp.continuous).continuousAt.comp
        (continuousAt_const.mul (continuousAt_const.add hs)))

/-- The sectors fill the disc. -/
theorem exists_sectorCell_eq (hg : 0 < g) {w : ℂ} (hw : ‖w‖ ≤ 1) :
    ∃ d : Side g, ∃ a ∈ Icc (-1 : ℝ) 1, ∃ l ∈ Icc (0 : ℝ) 1, sectorCell d a l = w := by
  rcases eq_or_ne w 0 with rfl | hw0
  · exact ⟨(⟨0, hg⟩, 0), 0, ⟨by norm_num, by norm_num⟩, 1, right_mem_Icc.2 zero_le_one,
      by simp [sectorCell, sectorRadius, polar]⟩
  obtain ⟨θ, hθ, hθw⟩ := exists_polar_eq hg w (1 / 2)
  set ρ := ‖w‖
  have hρ : 0 < ρ := norm_pos_iff.2 hw0
  have hx : (0 : ℝ) ≤ (θ - 1 / 2) / 2 := by linarith [hθ.1]
  set M := ⌊(θ - 1 / 2) / 2⌋₊ with hMdef
  have hM : M < 4 * g := by
    rw [Nat.floor_lt hx]; push_cast; linarith [hθ.2]
  obtain ⟨e, he⟩ := exists_sideIndex_eq hM
  obtain ⟨r, hr⟩ := Finite.surjective_of_injective arcPlace_injective e.2
  have f1 : (M : ℝ) ≤ (θ - 1 / 2) / 2 := Nat.floor_le hx
  have f2 : (θ - 1 / 2) / 2 < M + 1 := Nat.lt_floor_add_one _
  set v := θ - (2 * (M : ℝ) + 3 / 2) with hvdef
  have hv : |v| ≤ 1 := abs_le.2 ⟨by linarith, by linarith⟩
  set C := 2 * |v| * ρ + 1 - ρ with hC
  have h0 : 0 ≤ |v| := abs_nonneg v
  obtain ⟨l, hl, hfl⟩ := intermediate_value_Icc (f := fun l : ℝ => l * (1 - C + l))
    (max_le zero_le_one (by nlinarith : C - 1 ≤ 1)) (by fun_prop)
    (show 1 - ρ ∈ Icc _ _ by
      refine ⟨?_, by nlinarith⟩
      rcases max_cases 0 (C - 1) with ⟨h, -⟩ | ⟨h, -⟩ <;> rw [h] <;> nlinarith)
  have hl0 : 0 ≤ l := (le_max_left _ _).trans hl.1
  have hlC : C - 1 ≤ l := (le_max_right _ _).trans hl.1
  simp only at hfl
  have hb : 0 ≤ C - l := by
    by_contra h
    push Not at h
    have h1 : l * 1 < l * (1 - C + l) := by
      refine mul_lt_mul_of_pos_left (by linarith) ?_
      nlinarith
    nlinarith
  have hb1 : C - l ≤ 1 := sub_le_comm.1 hlC
  have habs : ∀ c : ℝ, |c| = 1 → |c * (C - l)| = C - l := fun c hc => by
    rw [abs_mul, hc, one_mul, abs_of_nonneg hb]
  refine ⟨(e.1, r), (if v < 0 then -1 else 1) * (C - l), abs_le.1 ?_, l, ⟨hl0, hl.2⟩, ?_⟩
  · rw [habs _ (by split_ifs <;> simp)]; exact hb1
  · have hρ' : sectorRadius ((if v < 0 then -1 else 1) * (C - l)) l = ρ := by
      rw [sectorRadius, habs _ (by split_ifs <;> simp)]
      linear_combination -hfl
    have hshift : sectorShift ((if v < 0 then -1 else 1) * (C - l)) l = v := by
      rw [sectorShift, hρ', div_eq_iff (by positivity)]
      split_ifs with h
      · rw [abs_of_neg h] at hC
        linear_combination -hC + hfl
      · rw [abs_of_nonneg (not_lt.1 h)] at hC
        linear_combination hC - hfl
    rw [sectorCell, hρ', hshift, ← hθw]
    congr 1
    simp only [sectorAngle, hr, Prod.mk.eta, he, v]
    exact add_sub_cancel _ _

/-- The point of the plane as a vector. -/
def planeVector (z : ℂ) : EuclideanSpace ℝ (Fin 2) := !₂[z.re, z.im]

/-- The plane is the space of vectors. -/
theorem norm_planeVector (z : ℂ) : ‖planeVector z‖ = ‖z‖ := by
  simp [planeVector, EuclideanSpace.norm_eq, Fin.sum_univ_two, Complex.norm_def,
    Complex.normSq_apply, pow_two]

/-- **The polygon model of genus `g ≥ 1` is the standard surface.** -/
theorem nonempty_homeomorph_standard (hg : 0 < g) :
    Nonempty (ClosedSurface g ≃ₜ Surface.standard g) := by
  classical
  obtain ⟨Q, _, _, _, inc, cap, Φ, -, -, hinc, hcap, hrange, hout, -, -⟩ :=
    Surface.BandModel.exists_loneModel (g := g) (n := 0) (by omega)
      (Surface.isOfType_of_homeomorph_standard (Homeomorph.refl (Surface.standard g)))
      (γ := fun k => k.elim0) (fun k => k.elim0) (fun k => k.elim0) (fun k => k.elim0)
      (fun k => k.elim0)
  let u : ℂ := polar g (1 / 2) (1 / 2)
  have hu : ‖u‖ = 1 / 2 := by simp [u, norm_polar]
  have hu0 : u ≠ 0 := norm_ne_zero_iff.1 (by rw [hu]; norm_num)
  have hflat : ∀ (d : Side g) (a : Icc (-1 : ℝ) 1) (l : unitInterval),
      ((sectorCell d a l, 0) : ℂ × ℝ) ∈ loneCarrier g 0 := fun d a l => by
    obtain ⟨N, -, hN⟩ := exists_normal_sector hg d a.2 l
    exact hN ▸ N.point_mem
  let P : closedBall (0 : ℂ) 1 ⊕ (Side g × unitInterval × unitInterval) ⊕
      (Side g × Icc (-1 : ℝ) 1 × unitInterval) → Disc :=
    Sum.elim (fun z => ⟨z * u, mem_closedBall_zero_iff.2 (by
      rw [norm_mul, hu]; linarith [mem_closedBall_zero_iff.1 z.2])⟩)
      (Sum.elim (fun c => cellPoint g (bandTurn c.1 c.2.1) c.2.2)
        (fun c => cellPoint g (sectorTurn c.1 c.2.1) c.2.2))
  let M : closedBall (0 : ℂ) 1 ⊕ (Side g × unitInterval × unitInterval) ⊕
      (Side g × Icc (-1 : ℝ) 1 × unitInterval) → Q :=
    Sum.elim (fun z => cap (planeVector z))
      (Sum.elim (fun c => inc ⟨bandCell c.1 c.2.1 c.2.2, Or.inr (mem_iUnion.2 ⟨_, _, rfl⟩)⟩)
        (fun c => inc ⟨(sectorCell c.1 c.2.1 c.2.2, 0), hflat c.1 c.2.1 c.2.2⟩))
  have hnot : ∀ (z : ℂ), ‖z‖ < 1 → ∀ y, cap (planeVector z) ≠ inc y := fun z hz y h =>
    (hrange ▸ mem_range_self y : inc y ∈ (cap '' ball 0 1)ᶜ)
      ⟨_, mem_ball_zero_iff.2 (by rwa [norm_planeVector]), h⟩
  have key : ∀ c, (∃ z : ℂ, ‖z‖ < 1 ∧ polygonCode g (P c) = .inl (z * u) ∧
      M c = cap (planeVector z)) ∨
      ∃ N : Normal g, polygonCode g (P c) = N.code ∧ M c = inc ⟨N.point, N.point_mem⟩ := by
    rintro (⟨z, hz⟩ | ⟨d, t, l⟩ | ⟨d, a, l⟩)
    · have hcode : polygonCode g (P (.inl ⟨z, hz⟩)) = .inl (z * u) := if_pos (by
        show ‖z * u‖ < 1
        rw [norm_mul, hu]
        linarith [mem_closedBall_zero_iff.1 hz])
      rcases lt_or_eq_of_le (mem_closedBall_zero_iff.1 hz) with h | h
      · exact .inl ⟨z, h, hcode, rfl⟩
      obtain ⟨θ, hθ, hθz⟩ := exists_polar_eq hg z 0
      rw [h] at hθz
      rw [zero_add] at hθ
      have hm : ⌊θ⌋₊ < 8 * g := (Nat.floor_lt hθ.1).2 (by push_cast; exact hθ.2)
      have hs : θ - ⌊θ⌋₊ ∈ unitInterval :=
        ⟨by linarith [Nat.floor_le hθ.1], sub_le_iff_le_add'.2 (Nat.lt_floor_add_one θ).le⟩
      obtain ⟨N, hN, hN'⟩ := exists_normal_chain hg hm ⟨_, hs⟩
      refine .inr ⟨N, ?_, ?_⟩
      · rw [hcode, hN]
        congr 1
        rw [← hθz]
        simp only [u, polar, add_sub_cancel, mul_add, Circle.exp_add, Circle.coe_mul]
        push_cast
        ring
      · have := hout ⌊θ⌋₊ (length_outerChain_zero ▸ hm) ⟨_, hs⟩ (hN' ▸ N.point_mem)
        refine Eq.trans ?_ ((congrArg inc (Subtype.ext hN')).trans this).symm
        simp only [M, Sum.elim_inl]
        congr 1
        rw [length_outerChain_zero]
        have hexp : Circle.exp (step g * θ) =
            Circle.exp (2 * Real.pi * ((⌊θ⌋₊ : ℝ) + (θ - ⌊θ⌋₊)) / (8 * g : ℕ)) := by
          rw [← step_mul hg, add_sub_cancel]
          congr 1
          push_cast
          field_simp
        rw [← hexp]
        conv_lhs => rw [← hθz, polar, Complex.ofReal_one, one_mul]
        rfl
    · obtain ⟨N, hN, hN'⟩ := exists_normal_band hg d t l
      exact .inr ⟨N, hN, congrArg inc (Subtype.ext hN'.symm)⟩
    · obtain ⟨N, hN, hN'⟩ := exists_normal_sector hg d a.2 l
      exact .inr ⟨N, hN, congrArg inc (Subtype.ext hN'.symm)⟩
  have fibre : ∀ x y, (Quotient.mk (Setoid.ker (polygonCode g)) (P x) : ClosedSurface g) =
      Quotient.mk _ (P y) ↔ M x = M y := by
    intro x y
    rw [Setoid.mk_ker_eq_mk_ker_iff]
    rcases key x with ⟨z, hz, hx, hx'⟩ | ⟨N, hx, hx'⟩ <;>
      rcases key y with ⟨z', hz', hy, hy'⟩ | ⟨N', hy, hy'⟩ <;> rw [hx, hy, hx', hy']
    · refine ⟨fun h => by rw [mul_right_cancel₀ hu0 (Sum.inl_injective h)], fun h => ?_⟩
      have h' := hcap.injective h
      have e : z = z' := Complex.ext (congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 0) h')
        (congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 1) h')
      rw [e]
    · refine iff_of_false (fun h => ?_) (hnot z hz _)
      have := Normal.le_norm_of_code_eq h.symm
      rw [norm_mul, hu] at this
      exact this.not_gt (mul_lt_of_lt_one_left (by norm_num) hz)
    · refine iff_of_false (fun h => ?_) fun h => hnot z' hz' _ h.symm
      have := Normal.le_norm_of_code_eq h
      rw [norm_mul, hu] at this
      exact this.not_gt (mul_lt_of_lt_one_left (by norm_num) hz')
    · exact (Normal.code_injective hg).eq_iff.trans
        ⟨fun h => by rw [h], fun h => Normal.point_injective hg (Subtype.ext_iff.1 (hinc h))⟩
  have hPc : Continuous P := by
    refine Continuous.sumElim ?_ (Continuous.sumElim ?_ ?_)
    · exact Continuous.subtype_mk (by fun_prop) _
    all_goals
      refine continuous_prod_of_discrete_left.2 fun d => Continuous.subtype_mk ?_ _
      simp only [polar, bandTurn, sectorTurn]
      fun_prop
  have hMc : Continuous M := by
    refine Continuous.sumElim ?_ (Continuous.sumElim ?_ ?_)
    · exact hcap.continuous.comp (by unfold planeVector; fun_prop)
    · refine inc.continuous.comp (Continuous.subtype_mk (continuous_prod_of_discrete_left.2
        fun d => ?_) _)
      refine (bandMap (sideBand d)).continuous.comp ?_
      obtain ⟨i, r⟩ := d
      have hh : Continuous half := Continuous.subtype_mk (by fun_prop) _
      fin_cases r <;> simp only [sideSquare] <;> exact Continuous.prodMk (by fun_prop) (by fun_prop)
    · refine inc.continuous.comp (Continuous.subtype_mk (continuous_prod_of_discrete_left.2
        fun d => (continuous_sectorCell d).prodMk continuous_const) _)
  have hPs : Surjective P := by
    intro w
    rcases le_or_gt ‖(w : ℂ)‖ (1 / 2) with h | h
    · refine ⟨.inl ⟨w / u, mem_closedBall_zero_iff.2 ?_⟩, Subtype.ext (div_mul_cancel₀ _ hu0)⟩
      rw [norm_div, hu]
      linarith
    obtain ⟨θ, hθ, hθw⟩ := exists_polar_eq hg (w : ℂ) (1 / 2)
    have hl : 2 * ‖(w : ℂ)‖ - 1 ∈ unitInterval :=
      ⟨by linarith, by linarith [mem_closedBall_zero_iff.1 w.2]⟩
    have hx : 0 ≤ θ - 1 / 2 := sub_nonneg.2 hθ.1
    obtain ⟨d, hd⟩ := exists_sideIndex_eq (g := g) (k := ⌊θ - 1 / 2⌋₊ / 2) (by
      have : ⌊θ - 1 / 2⌋₊ < 8 * g := (Nat.floor_lt hx).2 (by push_cast; linarith [hθ.2])
      omega)
    have f1 := Nat.floor_le hx
    have f2 := Nat.lt_floor_add_one (θ - 1 / 2)
    have pt : ∀ φ, φ = θ → cellPoint g φ ⟨_, hl⟩ = w := fun φ hφ => Subtype.ext (by
      simp only [cellPoint, hφ]
      rw [show (1 + (2 * ‖(w : ℂ)‖ - 1)) / 2 = ‖(w : ℂ)‖ by ring, hθw])
    rcases Nat.mod_two_eq_zero_or_one ⌊θ - 1 / 2⌋₊ with hp | hp
    · have hk : (⌊θ - 1 / 2⌋₊ : ℝ) = 2 * sideIndex d := by
        exact_mod_cast (by omega : ⌊θ - 1 / 2⌋₊ = 2 * sideIndex d)
      exact ⟨.inr (.inl (d, ⟨θ - 1 / 2 - 2 * sideIndex d, by constructor <;> linarith⟩, ⟨_, hl⟩)),
        pt _ (by simp [bandTurn]; ring)⟩
    · have hk : (⌊θ - 1 / 2⌋₊ : ℝ) = 2 * sideIndex d + 1 := by
        exact_mod_cast (by omega : ⌊θ - 1 / 2⌋₊ = 2 * sideIndex d + 1)
      exact ⟨.inr (.inr (d, ⟨2 * (θ - 2 - 2 * sideIndex d), by constructor <;> linarith⟩, ⟨_, hl⟩)),
        pt _ (by simp [sectorTurn]; ring)⟩
  have hMs : Surjective M := by
    intro y
    by_cases hy : y ∈ cap '' ball 0 1
    · obtain ⟨v, hv, rfl⟩ := hy
      have e : planeVector ⟨v 0, v 1⟩ = v := by ext i; fin_cases i <;> simp [planeVector]
      exact ⟨.inl ⟨⟨v 0, v 1⟩, mem_closedBall_zero_iff.2 (by
        rw [← norm_planeVector, e]; exact (mem_ball_zero_iff.1 hv).le)⟩, congrArg cap e⟩
    obtain ⟨⟨x, hx⟩, rfl⟩ : y ∈ range inc := hrange ▸ hy
    rcases hx with ⟨w, rfl⟩ | hx
    · obtain ⟨d, a, ha, l, hl, e⟩ := exists_sectorCell_eq hg (mem_closedBall_zero_iff.1 w.2)
      exact ⟨.inr (.inr (d, ⟨a, ha⟩, ⟨l, hl⟩)), congrArg inc (Subtype.ext (Prod.ext e rfl))⟩
    obtain ⟨(b | k), ⟨s, t⟩, rfl⟩ := mem_iUnion.1 hx
    swap
    · exact k.elim0
    suffices ∃ d t' l, bandCell d t' l = bandMap b (s, t) by
      obtain ⟨d, t', l, e⟩ := this
      exact ⟨.inr (.inl (d, t', l)), congrArg inc (Subtype.ext e)⟩
    rcases le_or_gt (s : ℝ) (1 / 2) with hs | hs
    · have e : half ⟨2 * s, by constructor <;> linarith [s.2.1]⟩ = s := by ext; simp [half]
      rcases b with i | i
      exacts [⟨(i, 1), unitInterval.symm t, ⟨2 * s, by constructor <;> linarith [s.2.1]⟩,
          by simp [bandCell, sideBand, sideSquare, e]⟩,
        ⟨(i, 2), unitInterval.symm t, ⟨2 * s, by constructor <;> linarith [s.2.1]⟩,
          by simp [bandCell, sideBand, sideSquare, e]⟩]
    · have e : unitInterval.symm (half ⟨2 - 2 * s, by constructor <;> linarith [s.2.2]⟩) = s := by
        ext; simp [half, unitInterval.coe_symm_eq]; ring
      rcases b with i | i
      exacts [⟨(i, 3), t, ⟨2 - 2 * s, by constructor <;> linarith [s.2.2]⟩,
          by simp [bandCell, sideBand, sideSquare, e]⟩,
        ⟨(i, 0), t, ⟨2 - 2 * s, by constructor <;> linarith [s.2.2]⟩,
          by simp [bandCell, sideBand, sideSquare, e]⟩]
  let q : _ → ClosedSurface g := Quotient.mk (Setoid.ker (polygonCode g)) ∘ P
  have hq : Continuous q := continuous_quotient_mk'.comp hPc
  obtain ⟨H, -⟩ := Surface.exists_homeomorph_of_fibres_eq hq
    (Quotient.mk_surjective.comp hPs) hMc hMs fibre
  exact ⟨H.trans Φ.symm⟩

/-- **The polygon model is a closed surface of genus `g`.** -/
theorem isOfType_closedSurface (g : ℕ) : Surface.IsOfType (ClosedSurface g) g 0 0 := by
  rcases Nat.eq_zero_or_pos g with rfl | hg
  · obtain ⟨e⟩ := Surface.FoldedSphere.nonempty_homeomorph_onePoint
    exact Surface.isOfType_of_homeomorph_standard
      (Canon.Models.RiemannSphereOnePoint.surfaceZeroHomeomorph.trans e)
  · obtain ⟨e⟩ := nonempty_homeomorph_standard hg
    exact Surface.isOfType_of_homeomorph_standard e

end StableMappingClass.Moduli.PolygonModel
