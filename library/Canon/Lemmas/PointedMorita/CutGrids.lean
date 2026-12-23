import Canon.FactorizationHomology.Grid
import Canon.Lemmas.HigherCat.CutIndex
import Canon.Lemmas.InfinityCat.CofinalAdjoint
import Canon.Lemmas.InfinityCat.NervePrism
import Canon.Lemmas.PointedMorita.CutVertices

/-!
# Cutting a box along slabs

The hyperplanes perpendicular to an axis cut it into intervals `(a v, b v)`, with one label `v` for
each.  A sequence of disjoint closed intervals in each of them gives slabs in space.  A box whose
sides start and end at given labels is cut along finitely many of the slabs between these labels,
and the parts form a grid.  The grids for all finite sets of slabs lie over the subdivisions of the
labels by sets of cuts.

## Main definitions

* `FactorizationHomology.IsSlabs`: sequences of disjoint closed intervals.
* `FactorizationHomology.IsLabelledBox`: boxes whose sides have given labels.
* `FactorizationHomology.IsCutBox.cutGrid`: the functor from sets of cuts to grids, with the cocone
  `FactorizationHomology.IsCutBox.cutCocone` over the whole box.
-/

universe u

open CategoryTheory SSet Simplicial Opposite MonoidalCategory InfinityCat

namespace FactorizationHomology

section Ends

variable {N : ℕ} {i j : Fin (N + 1)} {κ : Finset ℕ} {a b : Fin (N + 1) → ℝ}
  {y z : Fin (N + 1) → ℕ → ℝ} {lo hi : ℝ}

/-- The intervals `[y v k, z v k]` are disjoint and in increasing order in the interval
`(a v, b v)`, for every `v`. -/
structure IsSlabs (a b : Fin (N + 1) → ℝ) (y z : Fin (N + 1) → ℕ → ℝ) : Prop where
  gt : ∀ v k, a v < y v k
  lt : ∀ v k, y v k < z v k
  gap : ∀ v ⦃k k'⦄, k < k' → z v k < y v k'
  lt_b : ∀ v k, z v k < b v

/-- There are sequences of disjoint closed intervals in all intervals. -/
theorem exists_isSlabs (hab : ∀ v, a v < b v) : ∃ y z, IsSlabs a b y z := by
  choose u hu hu' _ using fun v => exists_seq_strictMono_tendsto' (hab v)
  exact ⟨fun v k => u v (2 * k), fun v k => u v (2 * k + 1), fun v k => (hu' v _).1,
    fun v k => hu v (Nat.lt_succ_self _), fun v k k' h => hu v (by omega), fun v k => (hu' v _).2⟩

variable (i lo z) in
/-- The left end of the part after a vertex: the end of its slab, or the end `lo` of the box. -/
def cutStop (ω : Fin (N + 1) ×ₗ ℕ) : ℝ := if (ofLex ω).1 = i then lo else z (ofLex ω).1 (ofLex ω).2

variable (j hi y) in
/-- The right end of the part before a vertex: the start of its slab, or the end `hi` of the
box. -/
def cutStart (ω : Fin (N + 1) ×ₗ ℕ) : ℝ := if (ofLex ω).1 = j then hi else y (ofLex ω).1 (ofLex ω).2

theorem cutStop_mem (h : IsSlabs a b y z) (hlo : a i < lo ∧ lo < b i) (ω : Fin (N + 1) ×ₗ ℕ) :
    a (ofLex ω).1 < cutStop i z lo ω ∧ cutStop i z lo ω < b (ofLex ω).1 := by
  unfold cutStop
  split_ifs with hω
  · rwa [hω]
  · exact ⟨(h.gt _ _).trans (h.lt _ _), h.lt_b _ _⟩

theorem cutStart_mem (h : IsSlabs a b y z) (hhi : a j < hi ∧ hi < b j) (ω : Fin (N + 1) ×ₗ ℕ) :
    a (ofLex ω).1 < cutStart j y hi ω ∧ cutStart j y hi ω < b (ofLex ω).1 := by
  unfold cutStart
  split_ifs with hω
  · rwa [hω]
  · exact ⟨h.gt _ _, (h.lt _ _).trans (h.lt_b _ _)⟩

theorem monotone_cutStop (h : IsSlabs a b y z) (hs : ∀ v v', v < v' → b v ≤ a v')
    (hlo : a i < lo ∧ lo < b i) : Monotone (cutStop i z lo) := fun ω ω' hle => by
  rcases Prod.Lex.le_iff.1 hle with h' | ⟨h₁, h₂⟩
  · exact ((cutStop_mem h hlo ω).2.trans_le ((hs _ _ h').trans (cutStop_mem h hlo ω').1.le)).le
  · unfold cutStop
    rw [h₁]
    split_ifs
    · exact le_rfl
    · rcases h₂.eq_or_lt with h₂ | h₂
      · rw [h₂]
      · exact ((h.gap _ h₂).trans (h.lt _ _)).le

theorem monotone_cutStart (h : IsSlabs a b y z) (hs : ∀ v v', v < v' → b v ≤ a v')
    (hhi : a j < hi ∧ hi < b j) : Monotone (cutStart j y hi) := fun ω ω' hle => by
  rcases Prod.Lex.le_iff.1 hle with h' | ⟨h₁, h₂⟩
  · exact ((cutStart_mem h hhi ω).2.trans_le ((hs _ _ h').trans (cutStart_mem h hhi ω').1.le)).le
  · unfold cutStart
    rw [h₁]
    split_ifs
    · exact le_rfl
    · rcases h₂.eq_or_lt with h₂ | h₂
      · rw [h₂]
      · exact ((h.lt _ _).trans (h.gap _ h₂)).le

/-- A slab has a positive width. -/
theorem cutStart_lt_cutStop (h : IsSlabs a b y z) {ω : Fin (N + 1) ×ₗ ℕ} (h₀ : i < (ofLex ω).1)
    (h₁ : (ofLex ω).1 < j) : cutStart j y hi ω < cutStop i z lo ω := by
  rw [cutStart, cutStop, if_neg h₁.ne, if_neg h₀.ne']
  exact h.lt _ _

/-- There is an interval between two neighbouring vertices. -/
theorem cutStop_lt_cutStart (h : IsSlabs a b y z) (hs : ∀ v v', v < v' → b v ≤ a v')
    (hlo : a i < lo ∧ lo < b i) (hhi : a j < hi ∧ hi < b j) (hlt : lo < hi)
    {ω ω' : Fin (N + 1) ×ₗ ℕ} (hω : ω ∈ (cutVertices i j κ).1) (hω' : ω' ∈ (cutVertices i j κ).1)
    (hle : ω < ω') : cutStop i z lo ω < cutStart j y hi ω' := by
  rcases Prod.Lex.lt_iff.1 hle with h' | ⟨h₁, h₂⟩
  · exact (cutStop_mem h hlo ω).2.trans_le ((hs _ _ h').trans (cutStart_mem h hhi ω').1.le)
  · rcases mem_cutVertices.1 hω with rfl | rfl | ⟨⟨h₃, h₄⟩, -⟩
    · rcases mem_cutVertices.1 hω' with rfl | rfl | ⟨⟨h₅, -⟩, -⟩
      · exact absurd h₂ (lt_irrefl _)
      · exact (if_pos rfl).trans_lt (hlt.trans_eq (if_pos rfl).symm)
      · exact absurd h₁ h₅.ne
    · rcases mem_cutVertices.1 hω' with rfl | rfl | ⟨⟨-, h₅⟩, -⟩
      · exact absurd h₂ (Nat.not_lt_zero _)
      · exact absurd h₂ (lt_irrefl _)
      · exact absurd h₁ h₅.ne'
    · rw [cutStop, cutStart, if_neg h₃.ne', ← h₁, if_neg h₄.ne]
      exact h.gap _ h₂

end Ends

variable {n : ℕ} {K : Fin n → SimplexCategory} {a b : ∀ d, Fin ((K d).len + 1) → ℝ}
  {y z : ∀ d, Fin ((K d).len + 1) → ℕ → ℝ} {i j : ∀ d, Fin ((K d).len + 1)} {lo hi : Fin n → ℝ}

variable (a b i j lo hi) in
/-- The box with the ends `lo` and `hi` *has the labels* `i` and `j`: in every direction `d` it
starts in the interval `(a d v, b d v)` for `v = i d` and ends in that for `v = j d`. -/
structure IsLabelledBox : Prop where
  lower : ∀ d, a d (i d) < lo d ∧ lo d < b d (i d)
  upper : ∀ d, a d (j d) < hi d ∧ hi d < b d (j d)
  lo_lt_hi : ∀ d, lo d < hi d

/-- There is a box with any given labels. -/
theorem exists_isLabelledBox (hab : ∀ d v, a d v < b d v) (hs : ∀ d v v', v < v' → b d v ≤ a d v')
    (hij : ∀ d, i d ≤ j d) : ∃ lo hi, IsLabelledBox a b i j lo hi := by
  refine ⟨fun d => (2 * a d (i d) + b d (i d)) / 3, fun d => (a d (j d) + 2 * b d (j d)) / 3,
    fun d => ?_, fun d => ?_, fun d => ?_⟩
  · have := hab d (i d)
    constructor <;> linarith
  · have := hab d (j d)
    constructor <;> linarith
  · have h₁ := hab d (i d)
    have h₂ := hab d (j d)
    rcases (hij d).eq_or_lt with h | h
    · rw [h] at h₁ ⊢
      linarith
    · have := hs d _ _ h
      linarith

/-- The labels of the boxes of a grid. -/
theorem Grid.isLabelledBox (g : Grid.{u} K a b) (i : Fin (DeltaN.numCells g.shape)) :
    IsLabelledBox a b
      (fun d => (g.over.hom d).toOrderHom ((DeltaN.cellEquiv g.shape).symm i d).castSucc)
      (fun d => (g.over.hom d).toOrderHom ((DeltaN.cellEquiv g.shape).symm i d).succ)
      (g.cellLo i) (g.cellHi i) :=
  ⟨fun d => ⟨(g.2.1 d _).1, (g.2.1 d _).2.1⟩, fun d => ⟨(g.2.1 d _).2.2.1, (g.2.1 d _).2.2.2.1⟩,
    g.cellLo_lt_cellHi i⟩

variable (a b y z i j lo hi) in
/-- A box with the labels `i` and `j`, together with slabs for all labels. -/
structure IsCutBox : Prop extends IsLabelledBox a b i j lo hi where
  separated : ∀ d v v', v < v' → b d v ≤ a d v'
  slabs : ∀ d, IsSlabs (a d) (b d) (y d) (z d)

namespace IsCutBox

section Ends

variable (h : IsCutBox a b y z i j lo hi) (κ : Finset ℕ) (d : Fin n)

include h in
theorem le : i d ≤ j d := le_of_not_gt fun h' => ((h.upper d).2.trans_le
  ((h.separated d _ _ h').trans ((h.lower d).1.trans (h.lo_lt_hi d)).le)).false

/-- The left end of the part after a vertex, by the number of the vertex. -/
def stop (_ : IsCutBox a b y z i j lo hi) (κ : Finset ℕ) (d : Fin n)
    (e : Fin ((cutVertices (i d) (j d) κ).size + 1)) : ℝ :=
  cutStop (i d) (z d) (lo d) ((cutVertices (i d) (j d) κ).enum e)

/-- The right end of the part before a vertex, by the number of the vertex. -/
def start (_ : IsCutBox a b y z i j lo hi) (κ : Finset ℕ) (d : Fin n)
    (e : Fin ((cutVertices (i d) (j d) κ).size + 1)) : ℝ :=
  cutStart (j d) (y d) (hi d) ((cutVertices (i d) (j d) κ).enum e)

theorem monotone_stop : Monotone (h.stop κ d) := fun _ _ he => by
  rw [stop, stop]
  exact monotone_cutStop (h.slabs d) (h.separated d) (h.lower d)
    ((cutVertices _ _ κ).monotone_enum he)

theorem monotone_start : Monotone (h.start κ d) := fun _ _ he => by
  rw [start, start]
  exact monotone_cutStart (h.slabs d) (h.separated d) (h.upper d)
    ((cutVertices _ _ κ).monotone_enum he)

theorem stop_zero : h.stop κ d 0 = lo d := by
  rw [stop, enum_zero (h.le d)]
  exact if_pos rfl

theorem start_last : h.start κ d (Fin.last _) = hi d := by
  rw [start, enum_last (h.le d)]
  exact if_pos rfl

variable {κ d}

theorem stop_mem (e) : a d (cutLabel (i d) (j d) κ e) < h.stop κ d e ∧
    h.stop κ d e < b d (cutLabel (i d) (j d) κ e) := by
  rw [stop]
  exact cutStop_mem (h.slabs d) (h.lower d) _

theorem start_mem (e) : a d (cutLabel (i d) (j d) κ e) < h.start κ d e ∧
    h.start κ d e < b d (cutLabel (i d) (j d) κ e) := by
  rw [start]
  exact cutStart_mem (h.slabs d) (h.upper d) _

theorem stop_lt_start {e e'} (he : e < e') : h.stop κ d e < h.start κ d e' := by
  rw [stop, start]
  exact cutStop_lt_cutStart (h.slabs d) (h.separated d) (h.lower d) (h.upper d) (h.lo_lt_hi d)
    (Subtype.prop _) (Subtype.prop _) ((cutVertices (i d) (j d) κ).enum.strictMono he)

theorem start_lt_stop {e} (h₀ : 0 < e) (h₁ : e < Fin.last _) : h.start κ d e < h.stop κ d e := by
  have h' := mem_of_enum (h.le d) h₀ h₁
  rw [stop, start]
  exact cutStart_lt_cutStop (h.slabs d) h'.1.1 h'.1.2

/-- More cuts do not move the ends of a vertex. -/
theorem stop_place {κ' : Finset ℕ} (hκ : κ ⊆ κ') (e) :
    h.stop κ' d (FiniteChain.place (cutVertices_mono hκ) e) = h.stop κ d e := by
  rw [stop, stop, FiniteChain.enum_place]

theorem start_place {κ' : Finset ℕ} (hκ : κ ⊆ κ') (e) :
    h.start κ' d (FiniteChain.place (cutVertices_mono hκ) e) = h.start κ d e := by
  rw [start, start, FiniteChain.enum_place]

end Ends

variable {ξ : DeltaN.corolla.{u} n ⟶ DeltaN.of K}
  (h : IsCutBox a b y z (lowerEnd.{u} ξ) (upperEnd.{u} ξ) lo hi)

/-- The grid with one box. -/
def grid : Grid.{u} K a b :=
  ⟨⟨Over.mk ξ, fun d _ => lo d, fun d _ => hi d⟩, fun d l => by
    obtain rfl : l = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
    exact ⟨(h.lower d).1, (h.lower d).2, (h.upper d).1, (h.upper d).2, h.lo_lt_hi d⟩,
    fun d l l' hl => absurd hl (Subsingleton.elim (α := Fin 1) l l' ▸ lt_irrefl _)⟩

/-- The grid of the parts of the box between the cuts. -/
def cutGridObj (κ : CutSet.{u}) : Grid.{u} K a b :=
  ⟨⟨Over.mk (cutOver ξ κ), fun d l => h.stop κ.cuts d (Fin.castSucc l),
    fun d l => h.start κ.cuts d (Fin.succ l)⟩,
    fun _ _ => ⟨(h.stop_mem _).1, (h.stop_mem _).2, (h.start_mem _).1, (h.start_mem _).2,
      h.stop_lt_start Fin.castSucc_lt_succ⟩,
    fun d l l' hl =>
      have hle : Fin.succ l ≤ Fin.castSucc l' := hl
      (h.start_lt_stop (Fin.succ_pos l) (hle.trans_lt (Fin.castSucc_lt_last l'))).trans_le
        (h.monotone_stop κ.cuts d hle)⟩

/-- The functor that sends a set of cuts to the grid of the parts of the box. -/
def cutGrid : CutSet.{u}ᵒᵖ ⥤ Grid.{u} K a b where
  obj κ := h.cutGridObj κ.unop
  map {κ κ'} f := ⟨(DeltaN.ActCell.toOver ξ).map ((cutFactorisation ξ).map f.unop),
    fun d l l' hl => by
      obtain ⟨h₁, h₂⟩ := (HigherCat.cutIndex_eq_succ_iff _ _ _).1 hl
      exact ⟨(h.stop_place f.unop.down (Fin.castSucc l')).symm.trans_le
          (h.monotone_stop κ.unop.cuts d (Fin.le_castSucc_iff.2 h₁)),
        (h.monotone_start κ.unop.cuts d h₂).trans_eq (h.start_place f.unop.down (Fin.succ l'))⟩⟩
  map_id κ := Subtype.ext ((congrArg (DeltaN.ActCell.toOver ξ).map
    ((cutFactorisation ξ).map_id κ.unop)).trans ((DeltaN.ActCell.toOver ξ).map_id _))
  map_comp f g := Subtype.ext ((congrArg (DeltaN.ActCell.toOver ξ).map
    ((cutFactorisation ξ).map_comp g.unop f.unop)).trans
      ((DeltaN.ActCell.toOver ξ).map_comp _ _))

/-- The parts between the cuts lie in the whole box. -/
def cutCocone : Limits.Cocone h.cutGrid where
  pt := h.grid
  ι :=
    { app := fun κ => ⟨((DeltaN.ActCell.cocone ξ).ι.app
          (op ((cutFactorisation ξ).obj κ.unop))).unop, fun d _ _ _ =>
        ⟨(h.stop_zero κ.unop.cuts d).symm.trans_le (h.monotone_stop κ.unop.cuts d (Fin.zero_le _)),
          (h.monotone_start κ.unop.cuts d (Fin.le_last _)).trans_eq (h.start_last κ.unop.cuts d)⟩⟩
      naturality := fun _ _ f => Subtype.ext (Quiver.Hom.op_inj
        ((DeltaN.ActCell.cocone ξ).ι.naturality ((cutFactorisation ξ).map f.unop).op)) }

/-- The cocone of the grids between the cuts lies over that of the factorisations. -/
theorem nerveCocone_cutCocone : nerveCocone h.cutCocone ≫ nerveMap Grid.toOver =
    nerveMap (cutFactorisation ξ).op ▷ Δ[1] ≫ nerveCocone (DeltaN.ActCell.cocone ξ) := by
  rw [nerveCocone_comp_nerveMap, nerveCocone, nerveCocone, whiskerRight_nerveMap_comp_nerveHomotopy]
  rfl

end IsCutBox

end FactorizationHomology
