/-
Space stratified by a book with any number of pages.
-/
import Canon.Geometry.Manifold.Stratified.Oriented.Cone
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Angle

/-!
# Space stratified by a book

For signs `ε` of `p` pages and `η` of the spine, space has the last axis as its line stratum,
oriented upwards with the sign `η`, the `p` half planes at the angles `2πα/p` as surface strata,
with the frames (radius, height) of sign `ε α`, and the rest as bulk, oriented as space.

* `BookSpace.strat`: that stratification; `BookSpace.chart`: the chart `(x, y, exp z)` of it read
  as a manifold with boundary.
* `BookSpace.lineChart`, `BookSpace.pageChart`: the charts of its line and surface strata.
* `BookSpace.page_eq_component`: each page is one stratum.
* `BookSpace.againstBulk`: space as one bulk stratum oriented against it.
-/

open Set Filter Topology TopologicalSpace SignedModel
open scoped Manifold

noncomputable section

namespace OrientedStratified.BookSpace

/-- The angle of page `α` among `p`. -/
def angle {p : ℕ} (α : Fin p) : ℝ := 2 * Real.pi * α / p

/-- The last axis. -/
def axis : Set (Euc 3) := {y | y 0 = 0 ∧ y 1 = 0}

/-- The open half plane at the angle of page `α`. -/
def page {p : ℕ} (α : Fin p) : Set (Euc 3) :=
  {y | ∃ r : ℝ, 0 < r ∧ y 0 = r * Real.cos (angle α) ∧ y 1 = r * Real.sin (angle α)}

/-- The half plane of page `α` with the axis. -/
def closedPage {p : ℕ} (α : Fin p) : Set (Euc 3) :=
  {y | y 0 * Real.sin (angle α) = y 1 * Real.cos (angle α) ∧
    0 ≤ y 0 * Real.cos (angle α) + y 1 * Real.sin (angle α)}

/-- The radius on page `α`. -/
def radius {p : ℕ} (α : Fin p) (y : Euc 3) : ℝ :=
  y 0 * Real.cos (angle α) + y 1 * Real.sin (angle α)

theorem continuous_apply3 (i : Fin 3) : Continuous fun y : Euc 3 => y i :=
  PiLp.continuous_apply 2 _ i

theorem isClosed_axis : IsClosed axis :=
  (isClosed_eq (continuous_apply3 0) continuous_const).inter
    (isClosed_eq (continuous_apply3 1) continuous_const)

theorem isClosed_closedPage {p : ℕ} (α : Fin p) : IsClosed (closedPage α) :=
  (isClosed_eq ((continuous_apply3 0).mul continuous_const)
      ((continuous_apply3 1).mul continuous_const)).inter
    (isClosed_le continuous_const (((continuous_apply3 0).mul continuous_const).add
      ((continuous_apply3 1).mul continuous_const)))

theorem radius_of_mem {p : ℕ} {α : Fin p} {y : Euc 3} (hy : y ∈ page α) :
    0 < radius α y ∧ y 0 = radius α y * Real.cos (angle α) ∧
      y 1 = radius α y * Real.sin (angle α) := by
  obtain ⟨r, hr, h0, h1⟩ := hy
  have : radius α y = r := by
    rw [radius, h0, h1]
    linear_combination r * Real.sin_sq_add_cos_sq (angle α)
  exact ⟨this.symm ▸ hr, this.symm ▸ h0, this.symm ▸ h1⟩

theorem closedPage_eq {p : ℕ} (α : Fin p) : closedPage α = axis ∪ page α := by
  ext y
  constructor
  · rintro ⟨h, hr⟩
    have hs := Real.sin_sq_add_cos_sq (angle α)
    have h0 : y 0 = radius α y * Real.cos (angle α) := by
      rw [radius]
      linear_combination Real.sin (angle α) * h - y 0 * hs
    have h1 : y 1 = radius α y * Real.sin (angle α) := by
      rw [radius]
      linear_combination (-Real.cos (angle α)) * h - y 1 * hs
    rcases eq_or_lt_of_le hr with h' | h'
    · refine Or.inl ⟨?_, ?_⟩
      · rw [h0, radius, ← h', zero_mul]
      · rw [h1, radius, ← h', zero_mul]
    · exact Or.inr ⟨_, h', h0, h1⟩
  · rintro (⟨h0, h1⟩ | h)
    · simp [closedPage, h0, h1]
    · obtain ⟨hr, h0, h1⟩ := radius_of_mem h
      exact ⟨by rw [h0, h1]; ring, hr.le⟩

theorem disjoint_axis_page {p : ℕ} (α : Fin p) {y : Euc 3} (h : y ∈ page α) : y ∉ axis := by
  rintro ⟨h0, h1⟩
  obtain ⟨hr, -⟩ := radius_of_mem h
  simp [radius, h0, h1] at hr

theorem page_injective {p : ℕ} {α β : Fin p} {y : Euc 3} (hα : y ∈ page α) (hβ : y ∈ page β) :
    α = β := by
  obtain ⟨r, hr, h0, h1⟩ := hα
  obtain ⟨s, hs, g0, g1⟩ := hβ
  have hrs : r = s := by
    refine (pow_left_inj₀ hr.le hs.le two_ne_zero).1 ?_
    linear_combination (r * Real.cos (angle α) + s * Real.cos (angle β)) * (h0.symm.trans g0) +
      (r * Real.sin (angle α) + s * Real.sin (angle β)) * (h1.symm.trans g1) -
      r ^ 2 * Real.sin_sq_add_cos_sq (angle α) + s ^ 2 * Real.sin_sq_add_cos_sq (angle β)
  subst hrs
  obtain ⟨k, hk⟩ := Real.Angle.angle_eq_iff_two_pi_dvd_sub.1
    (Real.Angle.cos_sin_inj (mul_left_cancel₀ hr.ne' (h0.symm.trans g0))
      (mul_left_cancel₀ hr.ne' (h1.symm.trans g1)))
  have hp : (0 : ℝ) < p := by exact_mod_cast α.pos
  have h2 : ((α : ℕ) : ℤ) - (β : ℕ) = k * p := by
    have h3 : ((α : ℕ) : ℝ) - (β : ℕ) = k * p := by
      rw [angle, angle] at hk
      field_simp at hk
      linarith
    exact_mod_cast h3
  have hk0 : k = 0 := by
    rcases lt_trichotomy k 0 with hk' | hk' | hk'
    · nlinarith [α.isLt, β.isLt]
    · exact hk'
    · nlinarith [α.isLt, β.isLt]
  rw [hk0, zero_mul] at h2
  exact Fin.ext (by omega)

variable {p : ℕ}

/-- The filtration of space by the axis and the pages. -/
def skeleton (p : ℕ) : ℕ → Set (Euc 3)
  | 0 => ∅
  | 1 => axis
  | 2 => axis ∪ ⋃ α : Fin p, page α
  | _ + 3 => univ

theorem stratum_one : stratumOf (skeleton p) 1 = axis := by
  ext y
  refine ⟨fun h => h.1, fun h => ⟨h, fun i hi => ?_⟩⟩
  rw [Nat.lt_one_iff.1 hi]
  exact id

theorem stratum_two : stratumOf (skeleton p) 2 = ⋃ α : Fin p, page α := by
  ext y
  constructor
  · rintro ⟨h | h, h'⟩
    · exact absurd h (h' 1 one_lt_two)
    · exact h
  · intro h
    obtain ⟨α, hα⟩ := mem_iUnion.1 h
    refine ⟨Or.inr h, fun i hi => ?_⟩
    interval_cases i
    · exact id
    · exact disjoint_axis_page α hα

theorem stratum_three :
    stratumOf (skeleton p) 3 = (axis ∪ ⋃ α : Fin p, closedPage α)ᶜ := by
  ext y
  have : axis ∪ ⋃ α : Fin p, closedPage α = skeleton p 2 := by
    ext z
    simp only [skeleton, closedPage_eq, mem_union, mem_iUnion]
    constructor
    · rintro (h | ⟨α, h | h⟩)
      exacts [Or.inl h, Or.inl h, Or.inr ⟨α, h⟩]
    · rintro (h | ⟨α, h⟩)
      exacts [Or.inl h, Or.inr ⟨α, Or.inr h⟩]
  rw [this]
  refine ⟨fun h => h.2 2 (by omega), fun h => ⟨trivial, fun i hi => ?_⟩⟩
  interval_cases i
  · exact id
  · exact fun h' => h (Or.inl h')
  · exact h

theorem isOpen_stratum_three : IsOpen (stratumOf (skeleton p) 3) := by
  rw [stratum_three]
  exact (isClosed_axis.union (isClosed_iUnion_of_finite isClosed_closedPage)).isOpen_compl

theorem not_mem_stratum (j : ℕ) {y : Euc 3} : y ∉ stratumOf (skeleton p) (j + 4) :=
  fun h => h.2 3 (by omega) trivial

/-- Page `α` inside the surface strata. -/
def pageSet (α : Fin p) : Set (stratumOf (skeleton p) 2) := Subtype.val ⁻¹' page α

theorem isClopen_pageSet (α : Fin p) : IsClopen (pageSet α) := by
  have hclosed : ∀ β : Fin p, pageSet β =
      (Subtype.val : stratumOf (skeleton p) 2 → Euc 3) ⁻¹' closedPage β := fun β => by
    ext ⟨y, hy⟩
    simp only [pageSet, closedPage_eq, mem_preimage, mem_union]
    refine ⟨Or.inr, fun h => h.resolve_left ?_⟩
    exact hy.2 1 one_lt_two
  refine ⟨hclosed α ▸ (isClosed_closedPage α).preimage continuous_subtype_val, ?_⟩
  have : pageSet α = (⋃ β ∈ ({α}ᶜ : Set (Fin p)), pageSet β)ᶜ := by
    ext ⟨y, hy⟩
    simp only [pageSet, mem_preimage, mem_compl_iff, mem_iUnion, mem_singleton_iff, exists_prop,
      not_exists, not_and]
    refine ⟨fun h β hβ h' => hβ (page_injective h' h), fun h => ?_⟩
    obtain ⟨β, hβ⟩ := mem_iUnion.1 (stratum_two ▸ hy)
    exact (not_not.1 fun hne => h β hne hβ : β = α) ▸ hβ
  rw [this]
  refine ((toFinite _).isClosed_biUnion fun β _ => ?_).isOpen_compl
  exact hclosed β ▸ (isClosed_closedPage β).preimage continuous_subtype_val

theorem continuous_radius (α : Fin p) : Continuous (radius α) :=
  ((continuous_apply3 0).mul continuous_const).add ((continuous_apply3 1).mul continuous_const)

/-- The point of space with the given coordinates. -/
def point (a b c : ℝ) : Euc 3 := (EuclideanSpace.equiv (Fin 3) ℝ).symm ![a, b, c]

theorem continuous_point {Z : Type*} [TopologicalSpace Z] {f g h : Z → ℝ} (hf : Continuous f)
    (hg : Continuous g) (hh : Continuous h) : Continuous fun z => point (f z) (g z) (h z) := by
  unfold point
  fun_prop

theorem point_mem_page (α : Fin p) {r : ℝ} (hr : 0 < r) (z : ℝ) :
    point (r * Real.cos (angle α)) (r * Real.sin (angle α)) z ∈ page α :=
  ⟨r, hr, by simp [point], by simp [point]⟩

/-- The chart of the axis by the height, with sign `η`. -/
def lineChart (η : ℤˣ) :
    OpenPartialHomeomorph (stratumOf (skeleton p) 1) (SignedModel (fullSpace 1)) where
  toFun y := (η, ⟨fun _ => y.1 2, trivial⟩)
  invFun q := ⟨point 0 0 (q.2.1 0), stratum_one.symm ▸ ⟨by simp [point], by simp [point]⟩⟩
  source := univ
  target := {q | q.1 = η}
  map_source' _ _ := rfl
  map_target' _ _ := trivial
  left_inv' y _ := by
    obtain ⟨h0, h1⟩ := stratum_one.subset y.2
    refine Subtype.ext (PiLp.ext fun i => ?_)
    fin_cases i <;> simp [point, h0, h1]
  right_inv' q hq := Prod.ext hq.symm (Subtype.ext (funext fun i => by
    rw [Subsingleton.elim i 0]
    simp [point]))
  open_source := isOpen_univ
  open_target := (isOpen_discrete {η}).preimage continuous_fst
  continuousOn_toFun := by
    have := continuous_apply3 2
    exact Continuous.continuousOn (by fun_prop)
  continuousOn_invFun := (Continuous.subtype_mk (continuous_point continuous_const continuous_const
    ((continuous_apply 0).comp (continuous_subtype_val.comp continuous_snd))) _).continuousOn

/-- The chart of page `α` by radius and height, with sign `ε α`. -/
def pageChart (ε : Fin p → ℤˣ) (α : Fin p) :
    OpenPartialHomeomorph (stratumOf (skeleton p) 2) (SignedModel (fullSpace 2)) where
  toFun y := (ε α, ⟨![radius α y.1, y.1 2], trivial⟩)
  invFun q := if h : 0 < q.2.1 0 then
      ⟨point (q.2.1 0 * Real.cos (angle α)) (q.2.1 0 * Real.sin (angle α)) (q.2.1 1),
        stratum_two.symm ▸ mem_iUnion.2 ⟨α, point_mem_page α h _⟩⟩
    else ⟨point (1 * Real.cos (angle α)) (1 * Real.sin (angle α)) 0,
        stratum_two.symm ▸ mem_iUnion.2 ⟨α, point_mem_page α one_pos _⟩⟩
  source := pageSet α
  target := {q | q.1 = ε α ∧ 0 < q.2.1 0}
  map_source' y hy := ⟨rfl, by simpa using (radius_of_mem hy).1⟩
  map_target' q hq := by
    simp only [hq.2, ↓reduceDIte]
    exact point_mem_page α hq.2 _
  left_inv' y hy := by
    obtain ⟨hr, h0, h1⟩ := radius_of_mem hy
    simp only [Matrix.cons_val_zero, hr, ↓reduceDIte]
    refine Subtype.ext (PiLp.ext fun i => ?_)
    fin_cases i <;> simp [point, ← h0, ← h1]
  right_inv' q hq := by
    simp only [hq.2, ↓reduceDIte]
    refine Prod.ext hq.1.symm (Subtype.ext (funext fun i => ?_))
    fin_cases i
    · simp [radius, point]
      linear_combination q.2.1 0 * Real.sin_sq_add_cos_sq (angle α)
    · simp [point]
  open_source := (isClopen_pageSet α).isOpen
  open_target := ((isOpen_discrete {ε α}).preimage continuous_fst).inter (isOpen_lt continuous_const
    ((continuous_apply 0).comp (continuous_subtype_val.comp continuous_snd)))
  continuousOn_toFun := by
    have := continuous_apply3 2
    have := continuous_radius α
    exact Continuous.continuousOn (by fun_prop)
  continuousOn_invFun := by
    have hc : ∀ i, Continuous fun q : SignedModel (fullSpace 2) => q.2.1 i := fun i =>
      (continuous_apply i).comp (continuous_subtype_val.comp continuous_snd)
    have hp : Continuous fun q : SignedModel (fullSpace 2) =>
        point (q.2.1 0 * Real.cos (angle α)) (q.2.1 0 * Real.sin (angle α)) (q.2.1 1) :=
      continuous_point ((hc 0).mul continuous_const) ((hc 0).mul continuous_const) (hc 1)
    refine IsInducing.subtypeVal.continuousOn_iff.2 (hp.continuousOn.congr fun q hq => ?_)
    simp [hq.2]

/-- The atlas of the pages with the signs `ε`. -/
def pageAtlas (ε : Fin p → ℤˣ) :
    MaximalAtlas (smoothGroupoid (fullSpace 2)) (stratumOf (skeleton p) 2) :=
  MaximalAtlas.generate (range (pageChart ε)) (fun x => by
      obtain ⟨α, hα⟩ := mem_iUnion.1 (stratum_two.subset x.2)
      exact ⟨_, mem_range_self α, hα⟩) fun a ha b hb => by
    obtain ⟨α, rfl⟩ := ha
    obtain ⟨β, rfl⟩ := hb
    by_cases h : α = β
    · subst h
      exact StructureGroupoid.mem_of_eqOnSource _
        (closedUnderRestriction_iff_id_le _ |>.1 inferInstance
          (idRestrGroupoid_mem (pageChart ε α).open_target)) (pageChart ε α).symm_trans_self
    · refine StructureGroupoid.locality _ fun q hq => ?_
      exact absurd (page_injective ((pageChart ε α).map_target hq.1) hq.2) h

theorem pageChart_mem (ε : Fin p → ℤˣ) (α : Fin p) : pageChart ε α ∈ (pageAtlas ε).charts :=
  MaximalAtlas.subset_generate _ _ (mem_range_self α)

/-- Space stratified by the book with page signs `ε` and spine sign `η`. -/
def strat (ε : Fin p → ℤˣ) (η : ℤˣ) : Stratification fullSpace 3 (Euc 3) where
  skeleton := skeleton p
  monotone := monotone_nat_of_le_succ fun j => by
    match j with
    | 0 => exact empty_subset _
    | 1 => exact subset_union_left
    | _ + 2 => exact subset_univ _
  skeleton_top := rfl
  orientation := eucAtlas 3 _
  strataAtlas
    | 0 => MaximalAtlas.generate ∅ (fun x => absurd x.2.1 id) fun _ h => absurd h id
    | 1 => singleChartAtlas (lineChart η) fun _ => trivial
    | 2 => pageAtlas ε
    | 3 => (eucAtlas 3 _).comap Subtype.val
        isOpen_stratum_three.isOpenEmbedding_subtypeVal.isLocalHomeomorph
    | j + 4 => MaximalAtlas.generate ∅ (fun x => absurd x.2 (not_mem_stratum j))
        fun _ h => absurd h id
  isModel := Or.inl rfl

theorem mem_single {H X : Type*} [TopologicalSpace H] [TopologicalSpace X]
    {G : StructureGroupoid H} [ClosedUnderRestriction G] (e : OpenPartialHomeomorph X H)
    (he : ∀ x, x ∈ e.source) : e ∈ (singleChartAtlas (G := G) e he).charts :=
  MaximalAtlas.subset_generate _ _ (show e ∈ ({e} : Set (OpenPartialHomeomorph X H)) from rfl)

/-- The chart `(x, y, exp z)` of space as a manifold with boundary. -/
def chart : OpenPartialHomeomorph (Euc 3) (SignedModel (halfSpace 3)) :=
  eucChart 3 ≫ₕ interiorChange 3

theorem mem_chart_source (y : Euc 3) : y ∈ chart.source :=
  ⟨trivial, trivial⟩

theorem chart_mem (ε : Fin p → ℤˣ) (η : ℤˣ) : chart ∈ (strat ε η).toHalf.orientation.charts :=
  MaximalAtlas.trans_mem_push _ _ (interiorChange_source 3) (Stratification.toHalf_mem_degreeGroupoid 3)
    (mem_single (eucChart 3) fun _ => mem_univ _)

theorem chart_fst (y : Euc 3) : (chart y).1 = 1 := rfl

theorem chart_zero (y : Euc 3) : (chart y).2.1 0 = y 0 := rfl

theorem chart_one (y : Euc 3) : (chart y).2.1 1 = y 1 := rfl

theorem chart_two (y : Euc 3) : (chart y).2.1 2 = Real.exp (y 2) := rfl

theorem mem_stratum_one {ε : Fin p → ℤˣ} {η : ℤˣ} {y : Euc 3} :
    y ∈ (strat ε η).toHalf.stratum 1 ↔ y 0 = 0 ∧ y 1 = 0 :=
  Set.ext_iff.1 stratum_one y

theorem mem_stratum_two {ε : Fin p → ℤˣ} {η : ℤˣ} {y : Euc 3} :
    y ∈ (strat ε η).toHalf.stratum 2 ↔ ∃ α : Fin p, y ∈ page α :=
  (Set.ext_iff.1 stratum_two y).trans mem_iUnion

theorem mem_stratum_three {ε : Fin p → ℤˣ} {η : ℤˣ} {y : Euc 3} :
    y ∈ (strat ε η).toHalf.stratum 3 ↔
      ¬(y 0 = 0 ∧ y 1 = 0) ∧ ∀ α : Fin p, y ∉ page α := by
  refine (Set.ext_iff.1 stratum_three y).trans ?_
  simp only [mem_compl_iff, mem_union, mem_iUnion, closedPage_eq, not_or, not_exists]
  exact ⟨fun h => ⟨h.1, fun α => (h.2 α).2⟩, fun h => ⟨h.1, fun α => ⟨h.1, h.2 α⟩⟩⟩

theorem stratum_zero (ε : Fin p → ℤˣ) (η : ℤˣ) : (strat ε η).toHalf.stratum 0 = ∅ :=
  eq_empty_of_forall_notMem fun _ h => h.1

/-- The height is a coordinate of sign `η` on the axis. -/
theorem exists_line_coords (ε : Fin p → ℤˣ) (η : ℤˣ) {y : Euc 3}
    (hy : y ∈ (strat ε η).toHalf.stratum 1) :
    ∃ c ∈ ((strat ε η).toHalf.strataAtlas 1).charts, ⟨y, hy⟩ ∈ c.source ∧
      ∀ z, (c z).1 = η ∧ ((c z).2 : Fin 1 → ℝ) = ![(chart z.1).2.1 2] :=
  ⟨lineChart η ≫ₕ interiorChange 1, MaximalAtlas.trans_mem_push _ _ (interiorChange_source 1)
      (Stratification.toHalf_mem_smoothGroupoid 1)
      (mem_single (lineChart η) fun _ => trivial),
    ⟨trivial, trivial⟩, fun _ => ⟨rfl, funext fun i => by rw [Subsingleton.elim i 0]; rfl⟩⟩

/-- Radius and height are coordinates of sign `ε α` on page `α`. -/
theorem exists_page_coords (ε : Fin p → ℤˣ) (η : ℤˣ) {α : Fin p} {y : Euc 3} (hy : y ∈ page α) :
    ∃ hy2 : y ∈ (strat ε η).toHalf.stratum 2, ∃ c ∈ ((strat ε η).toHalf.strataAtlas 2).charts,
      ⟨y, hy2⟩ ∈ c.source ∧ ∀ z, (c z).1 = ε α ∧
        ((c z).2 : Fin 2 → ℝ) = ![(chart z.1).2.1 0 * Real.cos (angle α) +
          (chart z.1).2.1 1 * Real.sin (angle α), (chart z.1).2.1 2] :=
  ⟨mem_stratum_two.2 ⟨α, hy⟩, pageChart ε α ≫ₕ interiorChange 2,
    MaximalAtlas.trans_mem_push _ _ (interiorChange_source 2)
      (Stratification.toHalf_mem_smoothGroupoid 2)
      (pageChart_mem ε α),
    ⟨hy, trivial⟩, fun _ => ⟨rfl, funext fun i => by fin_cases i <;> rfl⟩⟩

/-- The chart gives positive coordinates on the bulk. -/
theorem exists_bulk_coords (ε : Fin p → ℤˣ) (η : ℤˣ) {y : Euc 3}
    (hy : y ∈ (strat ε η).toHalf.stratum 3) :
    ∃ c ∈ ((strat ε η).toHalf.strataAtlas 3).charts, ⟨y, hy⟩ ∈ c.source ∧
      ∀ z, c z = chart z.1 := by
  have : Nonempty (stratumOf (skeleton p) 3) := ⟨⟨y, hy⟩⟩
  let ι := (isOpen_stratum_three (p := p)).isOpenEmbedding_subtypeVal.toOpenPartialHomeomorph
    Subtype.val
  refine ⟨(ι ≫ₕ eucChart 3) ≫ₕ interiorChange 3, MaximalAtlas.trans_mem_push _ _
    (interiorChange_source 3) (Stratification.toHalf_mem_smoothGroupoid 3) ?_,
    ⟨⟨mem_univ _, trivial⟩, trivial⟩, fun _ => rfl⟩
  show ι ≫ₕ eucChart 3 ∈ ((eucAtlas 3 (smoothGroupoid (fullSpace 3))).comap Subtype.val
    isOpen_stratum_three.isOpenEmbedding_subtypeVal.isLocalHomeomorph).charts
  unfold MaximalAtlas.comap
  exact MaximalAtlas.subset_generate _ _ ⟨eucChart 3, mem_single (eucChart 3) fun _ => mem_univ _,
    fun _ _ => trivial, fun _ _ => rfl⟩

theorem convex_page (α : Fin p) : Convex ℝ (page α) := by
  rintro x ⟨r, hr, hx0, hx1⟩ y ⟨s, hs, hy0, hy1⟩ a b ha hb hab
  refine ⟨a * r + b * s, ?_, ?_, ?_⟩
  · rcases eq_or_lt_of_le ha with rfl | ha'
    · rw [zero_add] at hab
      simp [hab, hs]
    · have := mul_pos ha' hr
      have := mul_nonneg hb hs.le
      linarith
  · simp [hx0, hy0]; ring
  · simp [hx1, hy1]; ring

/-- A page is one component of the surface strata. -/
theorem page_eq_component (ε : Fin p → ℤˣ) (η : ℤˣ) (α : Fin p) :
    ∃ y ∈ (strat ε η).toHalf.stratum 2,
      page α = connectedComponentIn ((strat ε η).toHalf.stratum 2) y := by
  have hy := point_mem_page α one_pos 0
  refine ⟨_, mem_stratum_two.2 ⟨α, hy⟩, Subset.antisymm
    ((convex_page α).isPreconnected.subset_connectedComponentIn hy fun z hz =>
      mem_stratum_two.2 ⟨α, hz⟩) ?_⟩
  rw [connectedComponentIn_eq_image (mem_stratum_two.2 ⟨α, hy⟩)]
  rintro _ ⟨z, hz, rfl⟩
  exact (isClopen_pageSet α).connectedComponent_subset hy hz

/-- The filtration with nothing below dimension three. -/
def bulkSkeleton : ℕ → Set (Euc 3) := fun j => if j < 3 then ∅ else univ

theorem bulk_stratum_three : stratumOf bulkSkeleton 3 = univ :=
  eq_univ_of_forall fun y => ⟨trivial, fun i hi => by simp [bulkSkeleton, hi]⟩

theorem bulk_stratum_ne {j : ℕ} (hj : j ≠ 3) : stratumOf bulkSkeleton j = ∅ :=
  eq_empty_of_forall_notMem fun y h => by
    rcases lt_or_gt_of_ne hj with h' | h'
    · simpa [bulkSkeleton, h'] using h.1
    · exact h.2 3 h' trivial

/-- The standard chart of the whole bulk with the sign `-1`. -/
def againstChart : OpenPartialHomeomorph (stratumOf bulkSkeleton 3) (SignedModel (fullSpace 3)) :=
  (Homeomorph.setCongr bulk_stratum_three).toOpenPartialHomeomorph ≫ₕ
    ((Homeomorph.Set.univ (Euc 3)).toOpenPartialHomeomorph ≫ₕ
      (eucChart 3 ≫ₕ (mulSign (-1)).toOpenPartialHomeomorph))

theorem mem_againstChart_source (x : stratumOf bulkSkeleton 3) : x ∈ againstChart.source :=
  ⟨trivial, trivial, trivial, trivial⟩

/-- Space as one bulk stratum, oriented against the manifold. -/
def againstBulk : Stratification fullSpace 3 (Euc 3) where
  skeleton := bulkSkeleton
  monotone i j hij := by
    simp only [bulkSkeleton]
    split_ifs <;> first | exact empty_subset _ | exact Subset.rfl | omega
  skeleton_top := rfl
  orientation := eucAtlas 3 _
  strataAtlas
    | 3 => singleChartAtlas againstChart mem_againstChart_source
    | 0 => MaximalAtlas.generate ∅ (fun x => absurd x.2 ((eq_empty_iff_forall_notMem.1
        (bulk_stratum_ne (j := 0) (by omega))) x.1)) fun _ h => absurd h id
    | 1 => MaximalAtlas.generate ∅ (fun x => absurd x.2 ((eq_empty_iff_forall_notMem.1
        (bulk_stratum_ne (j := 1) (by omega))) x.1)) fun _ h => absurd h id
    | 2 => MaximalAtlas.generate ∅ (fun x => absurd x.2 ((eq_empty_iff_forall_notMem.1
        (bulk_stratum_ne (j := 2) (by omega))) x.1)) fun _ h => absurd h id
    | j + 4 => MaximalAtlas.generate ∅ (fun x => absurd x.2 ((eq_empty_iff_forall_notMem.1
        (bulk_stratum_ne (j := j + 4) (by omega))) x.1)) fun _ h => absurd h id
  isModel := Or.inl rfl

theorem againstBulk_chart_mem : chart ∈ againstBulk.toHalf.orientation.charts :=
  MaximalAtlas.trans_mem_push _ _ (interiorChange_source 3)
    (Stratification.toHalf_mem_degreeGroupoid 3) (mem_single (eucChart 3) fun _ => mem_univ _)

/-- On the bulk the standard coordinates have the sign `-1`. -/
theorem exists_againstBulk_coords (y : Euc 3) :
    ∃ hy : y ∈ againstBulk.toHalf.stratum 3, ∃ c ∈ (againstBulk.toHalf.strataAtlas 3).charts,
      ⟨y, hy⟩ ∈ c.source ∧ ∀ z, (c z).1 = -1 ∧ (c z).2 = (chart z.1).2 :=
  ⟨(Set.ext_iff.1 bulk_stratum_three y).2 trivial, againstChart ≫ₕ interiorChange 3,
    MaximalAtlas.trans_mem_push _ _ (interiorChange_source 3)
      (Stratification.toHalf_mem_smoothGroupoid 3) (mem_single againstChart mem_againstChart_source),
    ⟨mem_againstChart_source _, trivial⟩, fun _ => ⟨rfl, rfl⟩⟩

end OrientedStratified.BookSpace

end
