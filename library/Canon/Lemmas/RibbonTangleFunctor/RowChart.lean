/-
Charts of the slab for bracketed rows of signed colours.
-/
import Canon.Lemmas.RibbonGraph.SmoothStep
import Canon.Lemmas.RibbonTangleFunctor.Chart
import Canon.Lemmas.RibbonTangleFunctor.Rows
import Canon.RibbonDiagram.Figure

/-!
# Charts of the slab for bracketed rows

The points of a bracketed row of signed colours lie in one line in the square.  An increasing map of
the line onto `(0, 1)` carries the ends of the edges of a ribbon tangle to these points.  Between
two rows such maps are blended to a chart of the slab.

## Main definitions

* `RibbonTangle.IsRowMap X v`: the map `v` carries the ends of the edges to the points of `X`.
* `RibbonTangle.rowChart v w`: the chart that goes from `v` at the bottom to `w` at the top.

## Main results

* `RibbonTangle.exists_isRowMap`: rows have such maps.
* `RibbonTangle.IsRowMap.isChart`: the chart between two rows.
-/

open Set Topology Real RibbonGraphB RibbonDiagramB CategoryTheory MonoidalCategory
open scoped ContDiff

noncomputable section

universe u

namespace ComparisonTheorems.RibbonTangleFunctor.RibbonTangle

open ComparisonTheorems.RibbonTangleFunctor

variable {V : Type u}

/-- The weight that grows from `0` to `1` across the wall `x = g z`, between the distances `a` and
`b`. -/
def wall (g : ℝ → ℝ) (a b : ℝ) (p : ℝ × ℝ) : ℝ := smoothStep a b (p.1 - g p.2)

/-- The weight of a smooth wall is smooth. -/
theorem contDiff_wall {g : ℝ → ℝ} (hg : ContDiff ℝ ∞ g) (a b : ℝ) : ContDiff ℝ ∞ (wall g a b) :=
  (contDiff_smoothStep a b).comp (contDiff_fst.sub (hg.comp contDiff_snd))

/-- The weight lies between `0` and `1`. -/
theorem wall_mem (g : ℝ → ℝ) (a b : ℝ) (p : ℝ × ℝ) : wall g a b p ∈ Icc (0 : ℝ) 1 :=
  ⟨smoothStep_nonneg _ _ _, smoothStep_le_one _ _ _⟩

/-- The weight does not decrease along the rows. -/
theorem fderiv_wall_nonneg {g : ℝ → ℝ} (hg : ContDiff ℝ ∞ g) {a b : ℝ} (hab : a < b) (p : ℝ × ℝ) :
    0 ≤ fderiv ℝ (wall g a b) p (1, 0) := by
  have h1 := ((contDiff_smoothStep a b).differentiable (by simp) (p.1 - g p.2)).hasFDerivAt.comp
    (p.1 - g p.2, p.2) (hasFDerivAt_fst (𝕜 := ℝ))
  have h2 := fderiv_shift ((contDiff_smoothStep a b).comp (contDiff_fst (F := ℝ))) hg p
  rw [h1.fderiv] at h2
  refine h2.symm ▸ ?_
  simpa using deriv_smoothStep_nonneg hab (p.1 - g p.2)

/-- An increasing map of the rows is smooth on the line. -/
theorem IsIncreasing.contDiff_line {v : ℝ → ℝ} (h : IsIncreasing fun p => v p.1) : ContDiff ℝ ∞ v :=
  h.contDiff.comp (contDiff_id.prodMk (contDiff_const (c := (0 : ℝ))))

/-- The map `v` of the line onto `(0, 1)` is increasing and carries the ends of the edges of a
tangle with the word of the row `X` to the points of `X`. -/
structure IsRowMap (X : FreeMonoidalCategory (V × Bool)) (v : ℝ → ℝ) : Prop where
  isIncreasing : IsIncreasing fun p => v p.1
  range_eq : range v = Ioo 0 1
  isReading : IsReading (word X) (boundary X) fun k => v (edgeEnd k (word X)[k].2)

/-- The family over a concatenation of lists consists of the families over the two lists. -/
theorem range_append {α β : Type*} (l m : List α) (f : ℕ → α → β) :
    (range fun k : Fin (l ++ m).length => f k (l ++ m)[k]) =
      (range fun k : Fin l.length => f k l[k]) ∪ range fun k : Fin m.length =>
        f (l.length + k) m[k] := by
  have hl : (l ++ m).length = l.length + m.length := List.length_append
  ext b
  constructor
  · rintro ⟨k, rfl⟩
    rcases lt_or_ge k.1 l.length with h | h
    · exact Or.inl ⟨⟨k, h⟩, by simp [List.getElem_append_left h]⟩
    · refine Or.inr ⟨⟨k - l.length, by have := k.2; omega⟩, ?_⟩
      simp only [Fin.getElem_fin, List.getElem_append_right h]
      congr 1
      omega
  · rintro (⟨k, rfl⟩ | ⟨k, rfl⟩)
    · exact ⟨⟨k, by omega⟩, by simp [List.getElem_append_left k.2]⟩
    · exact ⟨⟨l.length + k, by omega⟩, by simp⟩

/-- An increasing map of the line onto `(0, 1)` that carries the point `e` to the middle. -/
def lineMap (e x : ℝ) : ℝ := 1 / 2 + arctan (x - e) / π

/-- The map `lineMap e` carries the line onto `(0, 1)`. -/
theorem range_lineMap (e : ℝ) : range (lineMap e) = Ioo 0 1 := by
  have hpi := pi_pos
  ext y
  constructor
  · rintro ⟨x, rfl⟩
    have h1 : arctan (x - e) / π < 1 / 2 := by
      rw [div_lt_iff₀ hpi]
      linarith [arctan_lt_pi_div_two (x - e)]
    have h2 : -(1 / 2) < arctan (x - e) / π := by
      rw [lt_div_iff₀ hpi]
      linarith [neg_pi_div_two_lt_arctan (x - e)]
    constructor <;> unfold lineMap <;> linarith
  · rintro ⟨h1, h2⟩
    refine ⟨e + tan (π * (y - 1 / 2)), ?_⟩
    rw [lineMap, add_sub_cancel_left, arctan_tan (by nlinarith) (by nlinarith),
      mul_div_cancel_left₀ _ hpi.ne']
    ring

/-- The map `lineMap e` is increasing. -/
theorem isIncreasing_lineMap (e : ℝ) : IsIncreasing fun p => lineMap e p.1 := by
  have hpi := pi_pos
  refine ⟨contDiff_const.add ((contDiff_arctan.comp (contDiff_fst.sub contDiff_const)).div_const _),
    fun p => range_lineMap e ▸ mem_range_self _, fun p => ?_⟩
  have h : HasDerivAt (lineMap e) (1 / (1 + (p.1 - e) ^ 2) * 1 / π) p.1 :=
    (((hasDerivAt_arctan (p.1 - e)).comp p.1 ((hasDerivAt_id p.1).sub_const e)).div_const
      π).const_add _
  have h2 : HasFDerivAt (fun p : ℝ × ℝ => lineMap e p.1) _ p :=
    h.hasFDerivAt.comp p hasFDerivAt_fst
  rw [h2.fderiv]
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_fst',
    ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul, one_mul]
  positivity

/-- The map of two rows side by side: the map of the first row up to the last one of its `n` ends,
and the map of the second row from its first end on. -/
def besideMap (n : ℕ) (v w : ℝ → ℝ) (x : ℝ) : ℝ :=
  (1 - smoothStep (-(3 / 4)) (-(1 / 4)) (x - n)) * (v x / 2) +
    smoothStep (-(3 / 4)) (-(1 / 4)) (x - n) * ((1 + w (x - n)) / 2)

/-- Up to the last end of the first row, two rows side by side have the map of the first row, on the
left half. -/
theorem besideMap_of_le {n : ℕ} {v w : ℝ → ℝ} {x : ℝ} (h : x ≤ n - 3 / 4) :
    besideMap n v w x = v x / 2 := by
  rw [besideMap, smoothStep_of_le (by norm_num) (by linarith)]
  ring

/-- From the first end of the second row on, two rows side by side have the map of the second row,
on the right half. -/
theorem besideMap_of_ge {n : ℕ} {v w : ℝ → ℝ} {x : ℝ} (h : n - 1 / 4 ≤ x) :
    besideMap n v w x = (1 + w (x - n)) / 2 := by
  rw [besideMap, smoothStep_of_ge (by norm_num) (by linarith)]
  ring

/-- The map of two rows side by side. -/
theorem IsRowMap.beside {X Y : FreeMonoidalCategory (V × Bool)} {v w : ℝ → ℝ} (hv : IsRowMap X v)
    (hw : IsRowMap Y w) : IsRowMap (.tensor X Y) (besideMap (word X).length v w) := by
  set n := (word X).length
  have hi : IsIncreasing fun p => besideMap n v w p.1 :=
    hv.isIncreasing.beside (ψ := wall (fun _ => n) (-(3 / 4)) (-(1 / 4)))
      (hw.isIncreasing.shift contDiff_const) (contDiff_wall contDiff_const _ _) (wall_mem _ _ _)
      (fderiv_wall_nonneg contDiff_const (by norm_num))
  refine ⟨hi, subset_antisymm ?_ fun y hy => ?_, ?_⟩
  · rintro _ ⟨x, rfl⟩
    exact hi.mem (x, 0)
  · obtain ⟨x, hx⟩ := hv.range_eq.symm ▸ hy
    obtain ⟨x', hx'⟩ := hw.range_eq.symm ▸ hy
    refine mem_range_of_exists_le_of_exists_ge (IsIncreasing.contDiff_line hi).continuous
      ⟨min x (n - 3 / 4), ?_⟩ ⟨max (x' + n) (n - 1 / 4), ?_⟩
    · have h1 := (hv.isIncreasing.strictMono 0).monotone (min_le_left x (n - 3 / 4 : ℝ))
      rw [besideMap_of_le (min_le_right _ _)]
      linarith [hy.1]
    · have h1 := (hw.isIncreasing.strictMono 0).monotone
        (by linarith [le_max_left (x' + n) (n - 1 / 4 : ℝ)] :
          x' ≤ max (x' + n) (n - 1 / 4 : ℝ) - n)
      rw [besideMap_of_ge (le_max_right _ _)]
      linarith [hy.2]
  · refine Eq.trans ?_ (range_append (word X) (word Y) fun k a => ((1 / 2,
      besideMap n v w (edgeEnd k a.2)), ((1, 0) : ℝ × ℝ), a.1, !a.2)).symm
    refine congrArg₂ (· ∪ ·) ?_ ?_
    · rw [hv.isReading, ← range_comp]
      refine congrArg range (funext fun k => ?_)
      have h1 : edgeEnd k (word X)[k].2 ≤ n - 3 / 4 := by
        have h2 : (k : ℝ) + 1 ≤ n := by exact_mod_cast k.2
        unfold edgeEnd
        cases (word X)[k].2 <;> simp [outward] <;> linarith
      rw [besideMap_of_le h1]
      simp [Boundary.movePt, Block.lHalf, Block.app_rect, Block.lin_rect]
      ring
    · rw [hw.isReading, ← range_comp]
      refine congrArg range (funext fun k => ?_)
      have h1 : (n : ℝ) - 1 / 4 ≤ edgeEnd (n + k) (word Y)[k].2 := by
        unfold edgeEnd
        cases (word Y)[k].2 <;> simp [outward]; linarith
      have h2 : edgeEnd (n + k) (word Y)[k].2 - n = edgeEnd k (word Y)[k].2 := by
        unfold edgeEnd
        push_cast
        ring
      rw [besideMap_of_ge h1, h2]
      simp [Boundary.movePt, Block.rHalf, Block.app_rect, Block.lin_rect]
      ring

/-- **Rows have maps to the line.** -/
theorem exists_isRowMap (X : FreeMonoidalCategory (V × Bool)) : ∃ v, IsRowMap X v := by
  induction X with
  | of a =>
    refine ⟨lineMap (edgeEnd 0 (!a.2)), isIncreasing_lineMap _, range_lineMap _, ?_⟩
    have h : lineMap (edgeEnd 0 (!a.2)) (edgeEnd 0 (!a.2)) = 1 / 2 := by simp [lineMap]
    have : Nonempty (Fin (word (.of a)).length) := ⟨⟨0, one_pos⟩⟩
    refine (range_eq_singleton ?_).symm
    rintro ⟨k, hk⟩
    obtain rfl : k = 0 := Nat.lt_one_iff.1 hk
    simp [word, h]
  | unit =>
    refine ⟨lineMap 0, isIncreasing_lineMap _, range_lineMap _, ?_⟩
    exact (range_eq_empty_iff.2 ⟨fun k => k.elim0⟩).symm
  | tensor X Y ihX ihY =>
    obtain ⟨v, hv⟩ := ihX
    obtain ⟨w, hw⟩ := ihY
    exact ⟨_, hv.beside hw⟩

/-- A map that is the map of a row near a level is a chart there. -/
theorem IsRowMap.isLevelChart {X : FreeMonoidalCategory (V × Bool)} {v : ℝ → ℝ} (hv : IsRowMap X v)
    {u : ℝ × ℝ → ℝ} {top : Bool} (h : ∀ᶠ z in 𝓝 (level top), ∀ x, u (x, z) = v x) :
    IsLevelChart (word X) (boundary X) top u :=
  ⟨_, hv.isReading, fun _ => h.mono fun _ hz => hz _⟩

/-- The chart of the slab that goes from the map `v` at the bottom to the map `w` at the top. -/
def rowChart (v w : ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  (1 - smoothStep (1 / 3) (2 / 3) p.2) * v p.1 + smoothStep (1 / 3) (2 / 3) p.2 * w p.1

variable {X Y : FreeMonoidalCategory (V × Bool)} {v w : ℝ → ℝ}

/-- In the lower third of the slab the chart between two rows is the map of the lower row. -/
theorem rowChart_of_le {p : ℝ × ℝ} (h : p.2 ≤ 1 / 3) : rowChart v w p = v p.1 := by
  rw [rowChart, smoothStep_of_le (by norm_num) h]
  ring

/-- In the upper third of the slab the chart between two rows is the map of the upper row. -/
theorem rowChart_of_ge {p : ℝ × ℝ} (h : 2 / 3 ≤ p.2) : rowChart v w p = w p.1 := by
  rw [rowChart, smoothStep_of_ge (by norm_num) h]
  ring

/-- **The chart between two rows.** -/
theorem IsRowMap.isChart (hv : IsRowMap X v) (hw : IsRowMap Y w) :
    IsChart (word X) (word Y) (boundary X) (boundary Y) (rowChart v w) where
  toIsIncreasing := hv.isIncreasing.blend_level hw.isIncreasing (contDiff_smoothStep _ _)
    fun _ => ⟨smoothStep_nonneg _ _ _, smoothStep_le_one _ _ _⟩
  bottom := hv.isLevelChart <| by
    filter_upwards [gt_mem_nhds (show level false < 1 / 3 by norm_num [level])] with z hz x
    exact rowChart_of_le hz.le
  top := hw.isLevelChart <| by
    filter_upwards [lt_mem_nhds (show 2 / 3 < level true by norm_num [level])] with z hz x
    exact rowChart_of_ge hz.le

/-- The chart between two rows carries every line of constant height onto `(0, 1)`. -/
theorem IsRowMap.range_rowChart (hv : IsRowMap X v) (hw : IsRowMap Y w) (z : ℝ) :
    (range fun x => rowChart v w (x, z)) = Ioo 0 1 := by
  have hc : Continuous fun x => rowChart v w (x, z) :=
    (hv.isChart hw).contDiff.continuous.comp (continuous_id.prodMk continuous_const)
  refine subset_antisymm ?_ fun y hy => ?_
  · rintro _ ⟨x, rfl⟩
    exact (hv.isChart hw).mem (x, z)
  · obtain ⟨x, hx⟩ := hv.range_eq.symm ▸ hy
    obtain ⟨x', hx'⟩ := hw.range_eq.symm ▸ hy
    have h0 := smoothStep_nonneg (1 / 3 : ℝ) (2 / 3) z
    have h1 := smoothStep_le_one (1 / 3 : ℝ) (2 / 3) z
    have hv' := (hv.isIncreasing.strictMono 0).monotone
    have hw' := (hw.isIncreasing.strictMono 0).monotone
    refine mem_range_of_exists_le_of_exists_ge hc ⟨min x x', ?_⟩ ⟨max x x', ?_⟩
    · have e1 := hv' (min_le_left x x')
      have e2 := hw' (min_le_right x x')
      simp only [hx, hx'] at e1 e2
      show (1 - smoothStep (1 / 3) (2 / 3) z) * v _ + smoothStep (1 / 3) (2 / 3) z * w _ ≤ y
      nlinarith
    · have e1 := hv' (le_max_left x x')
      have e2 := hw' (le_max_right x x')
      simp only [hx, hx'] at e1 e2
      show y ≤ (1 - smoothStep (1 / 3) (2 / 3) z) * v _ + smoothStep (1 / 3) (2 / 3) z * w _
      nlinarith

/-- **Charts for rows exist**, and carry every line of constant height onto `(0, 1)`. -/
theorem exists_isChart (X Y : FreeMonoidalCategory (V × Bool)) :
    ∃ u, IsChart (word X) (word Y) (boundary X) (boundary Y) u ∧
      ∀ z, (range fun x => u (x, z)) = Ioo 0 1 := by
  obtain ⟨v, hv⟩ := exists_isRowMap X
  obtain ⟨w, hw⟩ := exists_isRowMap Y
  exact ⟨_, hv.isChart hw, hv.range_rowChart hw⟩

end ComparisonTheorems.RibbonTangleFunctor.RibbonTangle
