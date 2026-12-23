/-
Open surfaces glued from half planes along paired intervals of their edges.
-/
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Geometry.Manifold.IsManifold.Basic
import Mathlib.Geometry.Manifold.ContMDiff.Atlas
import Mathlib.Data.Sym.Sym2
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Topology.Separation.Hausdorff

/-!
# Gate surfaces

A gate surface is given by a set of sheets, each a copy of the upper half plane, and a set of
gates, each an open interval on the edge of a sheet, paired by a fixed-point-free involution into
pairs of equal length. The surface is the union of the sheets and of the gates, a gate being
identified with its mate by the translation composed with a half turn. It has an atlas with
transition maps `z ↦ ± z + c`: one chart for each sheet and, for each gate, the vertical strip over
its interval. These surfaces are the interiors of thickened graphs; removing a pair of gates is
cutting along an arc.

## Main definitions

* `StableMappingClass.EarleEells.GateData`: sheets and gates.
* `StableMappingClass.EarleEells.GateData.Point`: the surface, a Hausdorff manifold over `ℂ`.
* `StableMappingClass.EarleEells.GateData.param`: the parametrisations inverse to the charts.
-/

open Set Filter Topology Function
open scoped Manifold ContDiff

noncomputable section

namespace StableMappingClass.EarleEells

/-- A map `z ↦ ± z + c` of the plane. -/
def IsFlat (A : ℂ → ℂ) : Prop :=
  ∃ ε c : ℂ, (ε = 1 ∨ ε = -1) ∧ A = fun z => ε * z + c

namespace IsFlat

/-- The identity is flat. -/
theorem id : IsFlat (fun z => z) := ⟨1, 0, Or.inl rfl, by simp⟩

/-- A half turn is flat. -/
theorem const_sub (c : ℂ) : IsFlat (fun z => c - z) :=
  ⟨-1, c, Or.inr rfl, funext fun z => by ring⟩

/-- Composites of flat maps are flat. -/
theorem comp {A B : ℂ → ℂ} (hA : IsFlat A) (hB : IsFlat B) : IsFlat (A ∘ B) := by
  obtain ⟨ε, c, hε, rfl⟩ := hA
  obtain ⟨ε', c', hε', rfl⟩ := hB
  refine ⟨ε * ε', ε * c' + c, ?_, funext fun z => by simp; ring⟩
  rcases hε with rfl | rfl <;> rcases hε' with rfl | rfl <;> simp

/-- A flat map has a flat inverse. -/
theorem exists_inverse {A : ℂ → ℂ} (hA : IsFlat A) :
    ∃ B, IsFlat B ∧ (∀ z, B (A z) = z) ∧ ∀ z, A (B z) = z := by
  obtain ⟨ε, c, hε, rfl⟩ := hA
  refine ⟨fun z => ε * z - ε * c, ⟨ε, -(ε * c), hε, funext fun z => by ring⟩,
    fun z => ?_, fun z => ?_⟩ <;> rcases hε with rfl | rfl <;> ring

/-- Flat maps are smooth. -/
theorem contDiff {A : ℂ → ℂ} (hA : IsFlat A) {n : WithTop ℕ∞} : ContDiff ℝ n A := by
  obtain ⟨ε, c, -, rfl⟩ := hA
  exact (contDiff_const.mul contDiff_id).add contDiff_const

end IsFlat

/-- Sheets and paired gates. -/
structure GateData : Type 1 where
  /-- The sheets, each a copy of the upper half plane. -/
  Sheet : Type
  /-- The gates, each an interval on the edge of a sheet. -/
  Gate : Type
  /-- The sheet of a gate. -/
  sheet : Gate → Sheet
  /-- The left end of a gate. -/
  lo : Gate → ℝ
  /-- The right end of a gate. -/
  hi : Gate → ℝ
  /-- The gate identified with a gate. -/
  mate : Gate → Gate
  /-- Gates are nondegenerate. -/
  lo_lt_hi : ∀ g, lo g < hi g
  /-- The pairing is an involution. -/
  mate_mate : ∀ g, mate (mate g) = g
  /-- The pairing has no fixed gate. -/
  mate_ne : ∀ g, mate g ≠ g
  /-- Paired gates have equal length. -/
  length_mate : ∀ g, hi g - lo g = hi (mate g) - lo (mate g)
  /-- Different gates of one sheet are disjoint. -/
  disjoint : ∀ g g', sheet g = sheet g' → g ≠ g' →
    Disjoint (Ioo (lo g) (hi g)) (Ioo (lo g') (hi g'))

namespace GateData

variable (D : GateData)

/-- The interval of a gate. -/
def interval (g : D.Gate) : Set ℝ := Ioo (D.lo g) (D.hi g)

/-- The constant of the identification `x ↦ shift g - x` of a gate with its mate. -/
def shift (g : D.Gate) : ℝ := D.lo g + D.hi (D.mate g)

/-- The constant of the identification is symmetric. -/
theorem shift_mate (g : D.Gate) : D.shift (D.mate g) = D.shift g := by
  rw [shift, shift, D.mate_mate]
  linarith [D.length_mate g]

/-- The identification carries a gate into its mate. -/
theorem shift_sub_mem {g : D.Gate} {x : ℝ} (hx : x ∈ D.interval g) :
    D.shift g - x ∈ D.interval (D.mate g) := by
  have h := D.length_mate g
  constructor <;> simp only [shift] <;> linarith [hx.1, hx.2]

/-- A gate is determined by its sheet and one point of its interval. -/
theorem eq_of_mem {g g' : D.Gate} (hs : D.sheet g = D.sheet g') {x : ℝ} (hx : x ∈ D.interval g)
    (hx' : x ∈ D.interval g') : g = g' :=
  by_contra fun h => Set.disjoint_left.1 (D.disjoint g g' hs h) hx hx'

/-- Different gates of one sheet have disjoint closures. -/
def IsSeparated : Prop :=
  ∀ g g', D.sheet g = D.sheet g' → g ≠ g' → D.hi g < D.lo g' ∨ D.hi g' < D.lo g

/-- A pair of identified points of two gates. -/
def IsLine (s : Sym2 (D.Gate × ℝ)) : Prop :=
  ∃ g x, x ∈ D.interval g ∧ s = s((g, x), (D.mate g, D.shift g - x))

/-- The points of the surface. -/
@[ext]
structure Point where
  /-- A point of a sheet, or an identified pair of points of gates. -/
  val : (D.Sheet × {z : ℂ // 0 < z.im}) ⊕ {s : Sym2 (D.Gate × ℝ) // D.IsLine s}

/-- The point `z` of a sheet. -/
def sheetPoint (j : D.Sheet) (z : ℂ) : D.Point :=
  ⟨Sum.inl (j, if h : 0 < z.im then ⟨z, h⟩ else ⟨Complex.I, by simp⟩)⟩

open Classical in
/-- The point `x` of a gate. -/
def linePoint (g : D.Gate) (x : ℝ) : D.Point :=
  if h : x ∈ D.interval g then
    ⟨Sum.inr ⟨s((g, x), (D.mate g, D.shift g - x)), g, x, h, rfl⟩⟩
  else D.sheetPoint (D.sheet g) Complex.I

/-- Points of sheets are determined by sheet and position. -/
theorem sheetPoint_eq_iff {j j' : D.Sheet} {z z' : ℂ} (hz : 0 < z.im) (hz' : 0 < z'.im) :
    D.sheetPoint j z = D.sheetPoint j' z' ↔ j = j' ∧ z = z' := by
  simp [sheetPoint, Point.ext_iff, hz, hz', Prod.ext_iff]

/-- A point of a gate is on no sheet. -/
theorem linePoint_ne_sheetPoint {g : D.Gate} {x : ℝ} (hx : x ∈ D.interval g) (j : D.Sheet)
    (z : ℂ) : D.linePoint g x ≠ D.sheetPoint j z := by
  simp [linePoint, hx, sheetPoint, Point.ext_iff]

/-- A point of a gate equals exactly its partner on the mate. -/
theorem linePoint_eq_iff {g g' : D.Gate} {x x' : ℝ} (hx : x ∈ D.interval g)
    (hx' : x' ∈ D.interval g') :
    D.linePoint g x = D.linePoint g' x' ↔
      (g' = g ∧ x' = x) ∨ (g' = D.mate g ∧ x' = D.shift g - x) := by
  simp only [linePoint, dif_pos hx, dif_pos hx', Point.ext_iff, Sum.inr.injEq, Subtype.ext_iff,
    Sym2.eq_iff, Prod.mk.injEq]
  constructor
  · rintro (⟨⟨rfl, rfl⟩, -⟩ | ⟨-, e, e'⟩)
    · exact Or.inl ⟨rfl, rfl⟩
    · exact Or.inr ⟨e.symm, e'.symm⟩
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · exact Or.inl ⟨⟨rfl, rfl⟩, rfl, rfl⟩
    · refine Or.inr ⟨⟨(D.mate_mate g).symm, ?_⟩, rfl, rfl⟩
      rw [D.shift_mate]
      ring

/-- A point of a gate, read on the mate. -/
theorem linePoint_mate {g : D.Gate} {x : ℝ} (hx : x ∈ D.interval g) :
    D.linePoint (D.mate g) (D.shift g - x) = D.linePoint g x :=
  ((D.linePoint_eq_iff hx (D.shift_sub_mem hx)).2 (Or.inr ⟨rfl, rfl⟩)).symm

/-- Every point is on a sheet or on a gate. -/
theorem exists_rep (p : D.Point) :
    (∃ j z, 0 < z.im ∧ p = D.sheetPoint j z) ∨ ∃ g x, x ∈ D.interval g ∧ p = D.linePoint g x := by
  rcases p with ⟨⟨j, z, hz⟩ | ⟨s, g, x, hx, rfl⟩⟩
  · exact Or.inl ⟨j, z, hz, by simp [sheetPoint, hz]⟩
  · exact Or.inr ⟨g, x, hx, by simp [linePoint, hx]⟩

/-- The strip around a gate: the sheet of the gate above, that of its mate below. -/
def gateMap (g : D.Gate) (z : ℂ) : D.Point :=
  if 0 < z.im then D.sheetPoint (D.sheet g) z
  else if z.im < 0 then D.sheetPoint (D.sheet (D.mate g)) ((D.shift g : ℂ) - z)
  else D.linePoint g z.re

/-- The upper half of a strip. -/
theorem gateMap_of_pos {g : D.Gate} {z : ℂ} (hz : 0 < z.im) :
    D.gateMap g z = D.sheetPoint (D.sheet g) z := if_pos hz

/-- The lower half of a strip. -/
theorem gateMap_of_neg {g : D.Gate} {z : ℂ} (hz : z.im < 0) :
    D.gateMap g z = D.sheetPoint (D.sheet (D.mate g)) ((D.shift g : ℂ) - z) := by
  rw [gateMap, if_neg (not_lt.2 hz.le), if_pos hz]

/-- The middle line of a strip. -/
theorem gateMap_of_zero {g : D.Gate} {z : ℂ} (hz : z.im = 0) :
    D.gateMap g z = D.linePoint g z.re := by
  rw [gateMap, if_neg hz.le.not_gt, if_neg hz.ge.not_gt]

/-- The strip of the mate is the strip turned by a half turn. -/
theorem gateMap_mate {g : D.Gate} {z : ℂ} (hz : z.re ∈ D.interval g) :
    D.gateMap (D.mate g) ((D.shift g : ℂ) - z) = D.gateMap g z := by
  rcases lt_trichotomy z.im 0 with h | h | h
  · rw [gateMap_of_neg D h, gateMap_of_pos D (by simpa using h)]
  · rw [gateMap_of_zero D h, gateMap_of_zero D (by simpa using h), ← D.linePoint_mate hz]
    simp
  · rw [gateMap_of_pos D h, gateMap_of_neg D (by simpa using h), D.mate_mate, D.shift_mate,
      sub_sub_cancel]

/-- The parametrisations: the half plane of a sheet and the strip of a gate. -/
def param : D.Sheet ⊕ D.Gate → ℂ → D.Point := Sum.elim D.sheetPoint D.gateMap

/-- The domains of the parametrisations. -/
def dom : D.Sheet ⊕ D.Gate → Set ℂ :=
  Sum.elim (fun _ => {z | 0 < z.im}) fun g => {z | z.re ∈ D.interval g}

/-- The domains are open. -/
theorem isOpen_dom : ∀ i, IsOpen (D.dom i)
  | Sum.inl _ => isOpen_lt continuous_const Complex.continuous_im
  | Sum.inr _ => isOpen_Ioo.preimage Complex.continuous_re

/-- The parametrisations are injective. -/
theorem injOn_param : ∀ i, InjOn (D.param i) (D.dom i) := by
  rintro (j | g) z hz z' hz' e
  · exact ((D.sheetPoint_eq_iff hz hz').1 e).2
  replace e : D.gateMap g z = D.gateMap g z' := e
  replace hz : z.re ∈ D.interval g := hz
  replace hz' : z'.re ∈ D.interval g := hz'
  have key : ∀ u v : ℂ, u.re ∈ D.interval g → v.re ∈ D.interval g → 0 < u.im → v.im < 0 →
      D.gateMap g u ≠ D.gateMap g v := by
    intro u v hu hv hup hlow e
    rw [gateMap_of_pos D hup, gateMap_of_neg D hlow] at e
    obtain ⟨hs, hq⟩ := (D.sheetPoint_eq_iff hup (by simpa using hlow)).1 e
    refine D.mate_ne g (D.eq_of_mem hs.symm ?_ hu)
    rw [hq]
    simpa using D.shift_sub_mem hv
  rcases lt_trichotomy z.im 0 with h | h | h <;> rcases lt_trichotomy z'.im 0 with h' | h' | h'
  · rw [gateMap_of_neg D h, gateMap_of_neg D h'] at e
    exact sub_right_injective ((D.sheetPoint_eq_iff (by simpa using h) (by simpa using h')).1 e).2
  · rw [gateMap_of_neg D h, gateMap_of_zero D h'] at e
    exact absurd e.symm (D.linePoint_ne_sheetPoint hz' _ _)
  · exact absurd e.symm (key z' z hz' hz h' h)
  · rw [gateMap_of_zero D h, gateMap_of_neg D h'] at e
    exact absurd e (D.linePoint_ne_sheetPoint hz _ _)
  · rw [gateMap_of_zero D h, gateMap_of_zero D h', D.linePoint_eq_iff hz hz'] at e
    rcases e with ⟨-, e⟩ | ⟨e, -⟩
    · exact Complex.ext e.symm (h.trans h'.symm)
    · exact absurd e.symm (D.mate_ne g)
  · rw [gateMap_of_zero D h, gateMap_of_pos D h'] at e
    exact absurd e (D.linePoint_ne_sheetPoint hz _ _)
  · exact absurd e (key z z' hz hz' h h')
  · rw [gateMap_of_pos D h, gateMap_of_zero D h'] at e
    exact absurd e.symm (D.linePoint_ne_sheetPoint hz' _ _)
  · rw [gateMap_of_pos D h, gateMap_of_pos D h'] at e
    exact ((D.sheetPoint_eq_iff h h').1 e).2

/-- Near a parameter of a point of a sheet a parametrisation is a flat map into that sheet. -/
theorem exists_flat_of_eq_sheetPoint {i : D.Sheet ⊕ D.Gate} {z : ℂ} (hz : z ∈ D.dom i)
    {j : D.Sheet} {q : ℂ} (hq : 0 < q.im) (h : D.param i z = D.sheetPoint j q) :
    ∃ T, IsFlat T ∧ T z = q ∧ ∀ᶠ u in 𝓝 z, 0 < (T u).im ∧ D.param i u = D.sheetPoint j (T u) := by
  rcases i with j' | g
  · obtain ⟨rfl, rfl⟩ := (D.sheetPoint_eq_iff hz hq).1 h
    exact ⟨fun u => u, IsFlat.id, rfl,
      eventually_of_mem ((D.isOpen_dom (Sum.inl j')).mem_nhds hz) fun u hu => ⟨hu, rfl⟩⟩
  replace h : D.gateMap g z = D.sheetPoint j q := h
  rcases lt_trichotomy z.im 0 with hi | hi | hi
  · rw [gateMap_of_neg D hi] at h
    obtain ⟨rfl, rfl⟩ := (D.sheetPoint_eq_iff (by simpa using hi) hq).1 h
    refine ⟨fun u => (D.shift g : ℂ) - u, IsFlat.const_sub _, rfl, ?_⟩
    filter_upwards [Complex.continuous_im.continuousAt.eventually (Iio_mem_nhds hi)] with u hu
    exact ⟨by simpa using hu, D.gateMap_of_neg hu⟩
  · rw [gateMap_of_zero D hi] at h
    exact absurd h (D.linePoint_ne_sheetPoint hz _ _)
  · rw [gateMap_of_pos D hi] at h
    obtain ⟨rfl, rfl⟩ := (D.sheetPoint_eq_iff hi hq).1 h
    refine ⟨fun u => u, IsFlat.id, rfl, ?_⟩
    filter_upwards [Complex.continuous_im.continuousAt.eventually (Ioi_mem_nhds hi)] with u hu
    exact ⟨hu, D.gateMap_of_pos hu⟩

/-- Two parametrisations of one point differ near it by a flat map. -/
theorem exists_glue {i k : D.Sheet ⊕ D.Gate} {z w : ℂ} (hz : z ∈ D.dom i) (hw : w ∈ D.dom k)
    (h : D.param i z = D.param k w) :
    ∃ A, IsFlat A ∧ A z = w ∧ ∀ᶠ u in 𝓝 z, A u ∈ D.dom k ∧ D.param k (A u) = D.param i u := by
  rcases D.exists_rep (D.param i z) with ⟨j, q, hq, hp⟩ | ⟨g, x, hx, hp⟩
  · obtain ⟨T, hT, hTz, hTev⟩ := D.exists_flat_of_eq_sheetPoint hz hq hp
    obtain ⟨S, hS, hSw, hSev⟩ := D.exists_flat_of_eq_sheetPoint hw hq (h.symm.trans hp)
    obtain ⟨R, hR, hRS, hSR⟩ := hS.exists_inverse
    have hAz : (R ∘ T) z = w := by rw [comp_apply, hTz, ← hSw, hRS]
    refine ⟨R ∘ T, hR.comp hT, hAz, ?_⟩
    have hAc : Tendsto (R ∘ T) (𝓝 z) (𝓝 w) := by
      rw [← hAz]
      exact ((hR.comp hT).contDiff (n := 0)).continuous.tendsto z
    filter_upwards [hTev, hAc.eventually hSev, hAc.eventually ((D.isOpen_dom k).mem_nhds hw)]
      with u h1 h2 h3
    refine ⟨h3, ?_⟩
    rw [h2.2, h1.2, comp_apply, hSR]
  · have hline : ∀ l y, y ∈ D.dom l → D.param l y = D.linePoint g x →
        ∃ g', l = Sum.inr g' ∧ y.im = 0 ∧
          ((g' = g ∧ y.re = x) ∨ (g' = D.mate g ∧ y.re = D.shift g - x)) := by
      rintro (j | g') y hy e
      · exact absurd e.symm (D.linePoint_ne_sheetPoint hx j y)
      replace e : D.gateMap g' y = D.linePoint g x := e
      rcases lt_trichotomy y.im 0 with hi | hi | hi
      · rw [gateMap_of_neg D hi] at e
        exact absurd e.symm (D.linePoint_ne_sheetPoint hx _ _)
      · rw [gateMap_of_zero D hi] at e
        exact ⟨g', rfl, hi, (D.linePoint_eq_iff hx hy).1 e.symm⟩
      · rw [gateMap_of_pos D hi] at e
        exact absurd e.symm (D.linePoint_ne_sheetPoint hx _ _)
    obtain ⟨g1, rfl, hzi, hg1⟩ := hline i z hz hp
    obtain ⟨g2, rfl, hwi, hg2⟩ := hline k w hw (h.symm.trans hp)
    have hsame : (g2 = g1 ∧ w = z) ∨ (g2 = D.mate g1 ∧ w = (D.shift g1 : ℂ) - z) := by
      rcases hg1 with ⟨rfl, e1⟩ | ⟨rfl, e1⟩ <;> rcases hg2 with ⟨rfl, e2⟩ | ⟨rfl, e2⟩
      · exact Or.inl ⟨rfl, Complex.ext (e2.trans e1.symm) (hwi.trans hzi.symm)⟩
      · exact Or.inr ⟨rfl, Complex.ext (by simp [e1, e2]) (by simp [hwi, hzi])⟩
      · refine Or.inr ⟨(D.mate_mate _).symm, Complex.ext ?_ (by simp [hwi, hzi])⟩
        simp [e1, e2, D.shift_mate]
      · exact Or.inl ⟨rfl, Complex.ext (e2.trans e1.symm) (hwi.trans hzi.symm)⟩
    rcases hsame with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨fun u => u, IsFlat.id, rfl,
        eventually_of_mem ((D.isOpen_dom _).mem_nhds hz) fun u hu => ⟨hu, rfl⟩⟩
    · refine ⟨fun u => (D.shift g1 : ℂ) - u, IsFlat.const_sub _, rfl,
        eventually_of_mem ((D.isOpen_dom _).mem_nhds hz) fun u hu => ⟨?_, D.gateMap_mate hu⟩⟩
      change (((D.shift g1 : ℂ) - u).re) ∈ D.interval (D.mate g1)
      simpa using D.shift_sub_mem hu

/-- Every point is in the image of a parametrisation. -/
theorem exists_param (p : D.Point) : ∃ i, p ∈ D.param i '' D.dom i := by
  rcases D.exists_rep p with ⟨j, z, hz, rfl⟩ | ⟨g, x, hx, rfl⟩
  · exact ⟨Sum.inl j, z, hz, rfl⟩
  · exact ⟨Sum.inr g, x, by simpa [dom] using hx, D.gateMap_of_zero (by simp)⟩

/-- The chart inverse to a parametrisation, without topology. -/
def partialChart (i : D.Sheet ⊕ D.Gate) : PartialEquiv D.Point ℂ :=
  ((D.injOn_param i).toPartialEquiv (D.param i) (D.dom i)).symm

/-- A chart undoes its parametrisation. -/
theorem partialChart_param {i : D.Sheet ⊕ D.Gate} {z : ℂ} (hz : z ∈ D.dom i) :
    D.partialChart i (D.param i z) = z :=
  ((D.injOn_param i).toPartialEquiv (D.param i) (D.dom i)).left_inv hz

/-- The transition maps are locally flat. -/
theorem exists_flat_transition {i k : D.Sheet ⊕ D.Gate} {z : ℂ}
    (hz : z ∈ ((D.partialChart i).symm.trans (D.partialChart k)).source) :
    ∃ A, IsFlat A ∧ ∀ᶠ u in 𝓝 z, u ∈ ((D.partialChart i).symm.trans (D.partialChart k)).source ∧
      (D.partialChart i).symm.trans (D.partialChart k) u = A u := by
  obtain ⟨hz1, w, hw, e⟩ := hz
  obtain ⟨A, hA, -, hev⟩ := D.exists_glue hz1 hw e.symm
  refine ⟨A, hA, ?_⟩
  filter_upwards [hev, (D.isOpen_dom i).mem_nhds hz1] with u hu hu1
  refine ⟨⟨hu1, A u, hu.1, hu.2⟩, ?_⟩
  change D.partialChart k (D.param i u) = A u
  rw [← hu.2, D.partialChart_param hu.1]

/-- The atlas, without topology. -/
def core : ChartedSpaceCore ℂ D.Point where
  atlas := range D.partialChart
  chartAt p := D.partialChart (D.exists_param p).choose
  mem_chart_source p := (D.exists_param p).choose_spec
  chart_mem_atlas p := mem_range_self _
  open_source := by
    rintro _ _ ⟨i, rfl⟩ ⟨k, rfl⟩
    refine isOpen_iff_mem_nhds.2 fun z hz => ?_
    obtain ⟨A, -, hev⟩ := D.exists_flat_transition hz
    exact hev.mono fun u hu => hu.1
  continuousOn_toFun := by
    rintro _ _ ⟨i, rfl⟩ ⟨k, rfl⟩ z hz
    obtain ⟨A, hA, hev⟩ := D.exists_flat_transition hz
    exact ((hA.contDiff (n := 0)).continuous.continuousAt.congr
      (hev.mono fun u hu => hu.2.symm)).continuousWithinAt

instance instTopologicalSpacePoint : TopologicalSpace D.Point := D.core.toTopologicalSpace

instance instChartedSpacePoint : ChartedSpace ℂ D.Point := D.core.toChartedSpace

/-- The chart inverse to a parametrisation. -/
def chart (i : D.Sheet ⊕ D.Gate) : OpenPartialHomeomorph D.Point ℂ :=
  D.core.openPartialHomeomorph (D.partialChart i) (mem_range_self i)

/-- The chart is inverse to the parametrisation. -/
theorem chart_param {i : D.Sheet ⊕ D.Gate} {z : ℂ} (hz : z ∈ D.dom i) :
    D.chart i (D.param i z) = z := D.partialChart_param hz

/-- The parametrisation is inverse to the chart. -/
theorem param_chart {i : D.Sheet ⊕ D.Gate} {p : D.Point} (hp : p ∈ D.param i '' D.dom i) :
    D.param i (D.chart i p) = p := by
  obtain ⟨z, hz, rfl⟩ := hp
  rw [D.chart_param hz]

/-- The members of the atlas are the charts inverse to the parametrisations. -/
theorem exists_eq_chart {e : OpenPartialHomeomorph D.Point ℂ} (he : e ∈ atlas ℂ D.Point) :
    ∃ i, e = D.chart i := by
  change e ∈ ⋃ (c : PartialEquiv D.Point ℂ) (hc : c ∈ D.core.atlas),
    {D.core.openPartialHomeomorph c hc} at he
  simp only [mem_iUnion, mem_singleton_iff] at he
  obtain ⟨_, ⟨i, rfl⟩, rfl⟩ := he
  exact ⟨i, rfl⟩

/-- The charts belong to the atlas. -/
theorem chart_mem_atlas (i : D.Sheet ⊕ D.Gate) : D.chart i ∈ atlas ℂ D.Point := by
  change D.chart i ∈ ⋃ (c : PartialEquiv D.Point ℂ) (hc : c ∈ D.core.atlas),
    {D.core.openPartialHomeomorph c hc}
  simp only [mem_iUnion, mem_singleton_iff]
  exact ⟨_, mem_range_self i, rfl⟩

/-- The preferred chart of a point is one of the charts. -/
theorem exists_chartAt_eq (p : D.Point) : ∃ i, chartAt ℂ p = D.chart i :=
  D.exists_eq_chart (ChartedSpace.chart_mem_atlas p)

instance instIsManifoldPoint : IsManifold 𝓘(ℝ, ℂ) ∞ D.Point := by
  refine isManifold_of_contDiffOn _ _ _ fun e e' he he' => ?_
  obtain ⟨i, rfl⟩ := D.exists_eq_chart he
  obtain ⟨k, rfl⟩ := D.exists_eq_chart he'
  simp only [modelWithCornersSelf_coe, modelWithCornersSelf_coe_symm, preimage_id, range_id,
    inter_univ, comp_id, id_comp]
  intro z hz
  obtain ⟨A, hA, hev⟩ := D.exists_flat_transition hz
  exact (hA.contDiff.contDiffAt.congr_of_eventuallyEq (hev.mono fun u hu => hu.2)).contDiffWithinAt

/-- The parametrisations are continuous on their domains. -/
theorem continuousOn_param (i : D.Sheet ⊕ D.Gate) : ContinuousOn (D.param i) (D.dom i) :=
  (D.chart i).continuousOn_symm

/-- Images of open sets under the parametrisations are open. -/
theorem isOpen_param_image (i : D.Sheet ⊕ D.Gate) {U : Set ℂ} (hU : IsOpen U)
    (h : U ⊆ D.dom i) : IsOpen (D.param i '' U) :=
  (D.chart i).isOpen_image_symm_of_subset_target hU h

/-- The parametrisations are smooth. -/
theorem contMDiffOn_param (i : D.Sheet ⊕ D.Gate) :
    ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ (D.param i) (D.dom i) :=
  contMDiffOn_symm_of_mem_maximalAtlas
    (IsManifold.subset_maximalAtlas (D.chart_mem_atlas i))

/-- The distance of a point from the gates: zero on a gate, the height on a sheet. -/
def height (p : D.Point) : ℝ := Sum.elim (fun q => (q.2 : ℂ).im) (fun _ => 0) p.val

/-- The height at a point of a sheet. -/
theorem height_sheetPoint {j : D.Sheet} {z : ℂ} (hz : 0 < z.im) :
    D.height (D.sheetPoint j z) = z.im := by
  simp [height, sheetPoint, hz]

/-- The height in a parametrisation is the absolute value of the imaginary part. -/
theorem height_param : ∀ {i : D.Sheet ⊕ D.Gate} {z : ℂ}, z ∈ D.dom i →
    D.height (D.param i z) = |z.im| := by
  rintro (j | g) z hz
  · rw [show D.param (Sum.inl j) z = D.sheetPoint j z from rfl, D.height_sheetPoint hz]
    exact (abs_of_pos hz).symm
  change D.height (D.gateMap g z) = _
  rcases lt_trichotomy z.im 0 with h | h | h
  · rw [gateMap_of_neg D h, D.height_sheetPoint (by simpa using h), abs_of_neg h]
    simp
  · rw [gateMap_of_zero D h, h, abs_zero, linePoint, dif_pos (show z.re ∈ D.interval g from hz)]
    rfl
  · rw [gateMap_of_pos D h, D.height_sheetPoint h, abs_of_pos h]

/-- The height is continuous. -/
theorem continuous_height : Continuous D.height := by
  refine continuous_iff_continuousAt.2 fun p => ?_
  obtain ⟨i, z, hz, rfl⟩ := D.exists_param p
  have hmem : D.param i z ∈ (D.chart i).source := ⟨z, hz, rfl⟩
  refine ContinuousAt.congr (f := fun q => |(D.chart i q).im|) ?_ ?_
  · exact (Complex.continuous_im.continuousAt.comp ((D.chart i).continuousAt hmem)).abs
  · filter_upwards [(D.chart i).open_source.mem_nhds hmem] with q hq
    obtain ⟨w, hw, rfl⟩ := hq
    rw [D.chart_param hw, D.height_param hw]

instance instT2SpacePoint : T2Space D.Point := by
  refine ⟨fun p q hpq => ?_⟩
  by_cases hh : D.height p = D.height q
  swap
  · exact separated_by_continuous D.continuous_height hh
  -- two points in a common chart
  have hcommon : ∀ i, p ∈ (D.chart i).source → q ∈ (D.chart i).source →
      ∃ u v, IsOpen u ∧ IsOpen v ∧ p ∈ u ∧ q ∈ v ∧ Disjoint u v := by
    intro i hp hq
    obtain ⟨u, v, hu, hv, hpu, hqv, huv⟩ :=
      t2_separation (fun e => hpq ((D.chart i).injOn hp hq e))
    exact ⟨_, _, (D.chart i).isOpen_inter_preimage hu, (D.chart i).isOpen_inter_preimage hv,
      ⟨hp, hpu⟩, ⟨hq, hqv⟩, disjoint_left.2 fun x h h' => disjoint_left.1 huv h.2 h'.2⟩
  rcases D.exists_rep p with ⟨j, z, hz, rfl⟩ | ⟨g, x, hx, rfl⟩ <;>
    rcases D.exists_rep q with ⟨j', z', hz', rfl⟩ | ⟨g', x', hx', rfl⟩
  · by_cases hj : j = j'
    · subst hj
      exact hcommon (Sum.inl j) ⟨z, hz, rfl⟩ ⟨z', hz', rfl⟩
    · refine ⟨_, _, D.isOpen_param_image (Sum.inl j) (D.isOpen_dom _) subset_rfl,
        D.isOpen_param_image (Sum.inl j') (D.isOpen_dom _) subset_rfl, ⟨z, hz, rfl⟩,
        ⟨z', hz', rfl⟩, disjoint_left.2 ?_⟩
      rintro _ ⟨u, hu, rfl⟩ ⟨v, hv, e⟩
      exact hj ((D.sheetPoint_eq_iff hv hu).1 e).1.symm
  · have h0 : D.height (D.linePoint g' x') = 0 := by simp [height, linePoint, hx']
    rw [h0, D.height_sheetPoint hz] at hh
    exact absurd hh hz.ne'
  · have h0 : D.height (D.linePoint g x) = 0 := by simp [height, linePoint, hx]
    rw [h0, D.height_sheetPoint hz'] at hh
    exact absurd hh.symm hz'.ne'
  · by_cases hg : g' = g ∨ g' = D.mate g
    · refine hcommon (Sum.inr g) ⟨x, by simpa [dom] using hx, D.gateMap_of_zero (by simp)⟩ ?_
      rcases hg with rfl | rfl
      · exact ⟨x', by simpa [dom] using hx', D.gateMap_of_zero (by simp)⟩
      · refine ⟨((D.shift g - x' : ℝ) : ℂ), ?_, ?_⟩
        · have := D.shift_sub_mem hx'
          rw [D.mate_mate, D.shift_mate] at this
          simpa [dom] using this
        · change D.gateMap g _ = _
          rw [D.gateMap_of_zero (by simp), Complex.ofReal_re, ← D.linePoint_mate hx',
            D.mate_mate, D.shift_mate]
    · push Not at hg
      refine ⟨_, _, D.isOpen_param_image (Sum.inr g) (D.isOpen_dom _) subset_rfl,
        D.isOpen_param_image (Sum.inr g') (D.isOpen_dom _) subset_rfl,
        ⟨x, by simpa [dom] using hx, D.gateMap_of_zero (by simp)⟩,
        ⟨x', by simpa [dom] using hx', D.gateMap_of_zero (by simp)⟩, disjoint_left.2 ?_⟩
      rintro _ ⟨u, hu, rfl⟩ ⟨v, hv, e⟩
      replace hu : u.re ∈ D.interval g := hu
      replace hv : v.re ∈ D.interval g' := hv
      replace e : D.gateMap g' v = D.gateMap g u := e
      have hu' : ((D.shift g : ℂ) - u).re ∈ D.interval (D.mate g) := by
        simpa using D.shift_sub_mem hu
      have hv' : ((D.shift g' : ℂ) - v).re ∈ D.interval (D.mate g') := by
        simpa using D.shift_sub_mem hv
      rcases lt_trichotomy u.im 0 with h | h | h <;> rcases lt_trichotomy v.im 0 with h' | h' | h'
      · rw [gateMap_of_neg D h, gateMap_of_neg D h'] at e
        obtain ⟨hs, hq⟩ := (D.sheetPoint_eq_iff (by simpa using h') (by simpa using h)).1 e
        refine hg.1 ?_
        rw [← D.mate_mate g, ← D.mate_mate g', D.eq_of_mem hs hv' (hq ▸ hu')]
      · rw [gateMap_of_neg D h, gateMap_of_zero D h'] at e
        exact D.linePoint_ne_sheetPoint hv _ _ e
      · rw [gateMap_of_neg D h, gateMap_of_pos D h'] at e
        obtain ⟨hs, hq⟩ := (D.sheetPoint_eq_iff h' (by simpa using h)).1 e
        exact hg.2 (D.eq_of_mem hs hv (hq ▸ hu'))
      · rw [gateMap_of_zero D h, gateMap_of_neg D h'] at e
        exact D.linePoint_ne_sheetPoint hu _ _ e.symm
      · rw [gateMap_of_zero D h, gateMap_of_zero D h', D.linePoint_eq_iff hv hu] at e
        rcases e with ⟨e, -⟩ | ⟨e, -⟩
        · exact hg.1 e.symm
        · exact hg.2 (by rw [e, D.mate_mate])
      · rw [gateMap_of_zero D h, gateMap_of_pos D h'] at e
        exact D.linePoint_ne_sheetPoint hu _ _ e.symm
      · rw [gateMap_of_pos D h, gateMap_of_neg D h'] at e
        obtain ⟨hs, hq⟩ := (D.sheetPoint_eq_iff (by simpa using h') h).1 e
        exact hg.2 (by rw [← D.mate_mate g', D.eq_of_mem hs hv' (hq ▸ hu)])
      · rw [gateMap_of_pos D h, gateMap_of_zero D h'] at e
        exact D.linePoint_ne_sheetPoint hv _ _ e
      · rw [gateMap_of_pos D h, gateMap_of_pos D h'] at e
        obtain ⟨hs, hq⟩ := (D.sheetPoint_eq_iff h' h).1 e
        exact hg.1 (D.eq_of_mem hs hv (hq ▸ hu))

instance instSecondCountableTopologyPoint [Countable D.Sheet] [Countable D.Gate] :
    SecondCountableTopology D.Point := by
  have : ∀ i, SecondCountableTopology (D.chart i).source :=
    fun i => (D.chart i).secondCountableTopology_source
  refine TopologicalSpace.secondCountableTopology_of_countable_cover
    (U := fun i : D.Sheet ⊕ D.Gate => (D.chart i).source) (fun i => (D.chart i).open_source) ?_
  exact eq_univ_of_forall fun p => mem_iUnion.2 (D.exists_param p)

end GateData

end StableMappingClass.EarleEells
