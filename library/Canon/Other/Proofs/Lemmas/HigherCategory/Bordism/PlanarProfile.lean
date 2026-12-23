import Canon.Other.Proofs.HigherCategory.Bordism.Interval
import Canon.Other.Proofs.HigherCategory.Bordism.SmoothFamily
import Canon.Other.Proofs.HigherCategory.SimplicialSpace.Index
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Convex.PathConnected

/-!
# Planar profiles

A bordism of codimension one in a plane of two times `(t, t')` which is the graph `t' = q t` of a
smooth function, thickened by a width, is cut by a grid in `t` and one in `t'` when the graph
misses the intervals of the first grid and is regular over those of the second. Of further
directions the first has its intervals in the bands `(-∞, 1/4]` and `[3/4, ∞)`, and so has each
next one as long as all before it have intervals in both bands; otherwise it is free. A profile is
asked for where all of them have intervals in both bands. These data form a multi-simplicial space:
the
shapes of units, counits and their composites in an adjunction of bordisms.

## Main definitions

* `Canon.Bordism.PlanarProfile`: a width and a function cut by two families of intervals.
* `Canon.Bordism.PlanarGrid`: grids in bands with a profile where both bands are met.
* `Canon.Bordism.planarGrids`: the multi-simplicial space of these.
-/

open CategoryTheory Opposite Set

namespace Canon.Bordism

variable {a b a' b' l : ℕ} {c d e : SimplexCategory}

/-- A profile for the intervals `I` in the time `t` and `J` in the time `t'`: a width `σ` and a
function `q` of `t`. Over each interval of `I` the graph of `q` keeps the distance `σ` above or
below the window of `J`, and it has no critical point whose value is nearer than `σ` to an
interval of `J`. -/
@[ext]
structure PlanarProfile (I : IntervalFamily a l) (J : IntervalFamily b l) where
  /-- The width. -/
  width : C(TopologicalSimplex l, ℝ)
  /-- The function. -/
  fn : ℝ × TopologicalSimplex l → ℝ
  width_pos : ∀ s, 0 < width s
  smooth : IsSmoothAlongFibres fn univ
  /-- No critical value near an interval of `J`. -/
  regular : ∀ s, ∀ t ∈ Icc (I.lo 0 s) (I.hi (Fin.last a) s), ∀ j, ∀ t' ∈ Icc (J.lo j s) (J.hi j s),
    |t' - fn (t, s)| < width s → deriv (fun u ↦ fn (u, s)) t ≠ 0
  /-- Over each interval of `I` the graph is on one side of the window of `J`. -/
  side : ∀ s i, (∀ t ∈ Icc (I.lo i s) (I.hi i s), J.hi (Fin.last b) s + width s ≤ fn (t, s)) ∨
    ∀ t ∈ Icc (I.lo i s) (I.hi i s), fn (t, s) + width s ≤ J.lo 0 s

/-- A profile restricted along maps of indices and of parameters. -/
noncomputable def PlanarProfile.reindex {I : IntervalFamily a d.len} {J : IntervalFamily b d.len}
    (P : PlanarProfile I J) (g : Fin (a' + 1) →o Fin (a + 1)) (h : Fin (b' + 1) →o Fin (b + 1))
    (f : c ⟶ d) : PlanarProfile (I.reindex g f) (J.reindex h f) where
  width := P.width.comp (TopologicalSimplex.map f)
  fn x := P.fn (x.1, TopologicalSimplex.map f x.2)
  width_pos _ := P.width_pos _
  smooth := (P.smooth.pullback (TopologicalSimplex.map f).continuous).mono (subset_univ _)
  regular s _ ht j _ ht' := P.regular (TopologicalSimplex.map f s) _
    ⟨(I.monotone_lo _ (Fin.zero_le _)).trans ht.1, ht.2.trans (I.monotone_hi _ (Fin.le_last _))⟩
    (h j) _ ht'
  side s i := (P.side (TopologicalSimplex.map f s) (g i)).imp
    (fun H t ht ↦ le_trans (by
      gcongr
      · exact J.monotone_hi _ (Fin.le_last _)
      · exact le_rfl) (H t ht))
    (fun H t ht ↦ (H t ht).trans (J.monotone_lo _ (Fin.zero_le _)))

variable {j r : ℕ} {k k' k'' : Fin (r + 2 + j) → ℕ}

/-- The planar direction `t`, after `j` others. -/
def planarFst (j r : ℕ) : Fin (r + 2 + j) := ⟨j, by omega⟩

/-- The planar direction `t'`, after `t`. -/
def planarSnd (j r : ℕ) : Fin (r + 2 + j) := ⟨j + 1, by omega⟩

/-- Each direction before the `m`-th has intervals in both bands. -/
def MeetsBands (m : ℕ) (I : IntervalGrid k l) : Prop :=
  ∀ i : Fin (r + 2 + j), (i : ℕ) < m → ∀ s,
    (I i).hi 0 s ≤ 1 / 4 ∧ 3 / 4 ≤ (I i).lo (Fin.last _) s

/-- Each of the first `j` directions has intervals in both bands. -/
abbrev MeetsBothBands (I : IntervalGrid k l) : Prop := MeetsBands j I

/-- The intervals of each of the first `j` directions before which all directions meet both bands
lie in the bands `(-∞, 1/4]` and `[3/4, ∞)`. -/
def IsBanded (I : IntervalGrid k l) : Prop :=
  ∀ i : Fin (r + 2 + j), (i : ℕ) < j → MeetsBands i I →
    ∀ p s, (I i).hi p s ≤ 1 / 4 ∨ 3 / 4 ≤ (I i).lo p s

/-- An interval is in the same band at all parameters. -/
theorem IsBanded.le_quarter {I : IntervalGrid k l} (hI : IsBanded I) {i : Fin (r + 2 + j)}
    (hi : (i : ℕ) < j) (hm : MeetsBands i I) (p : Fin (k i + 1)) {s : TopologicalSimplex l}
    (h : (I i).hi p s ≤ 1 / 4) (s' : TopologicalSimplex l) : (I i).hi p s' ≤ 1 / 4 := by
  have : PreconnectedSpace (TopologicalSimplex l) :=
    isPreconnected_iff_preconnectedSpace.1
      ((convex_stdSimplex ℝ (Fin (l + 1))).isPreconnected)
  by_contra hs
  have h' : 3 / 4 < (I i).hi p s' :=
    ((hI i hi hm p s').resolve_left hs).trans_lt ((I i).lo_lt_hi p s')
  obtain ⟨u, hu⟩ := intermediate_value_univ₂ (a := s) (b := s') ((I i).continuous_hi p)
    (continuous_const (y := (1 / 2 : ℝ))) (by linarith) (by linarith)
  rcases hI i hi hm p u with h'' | h''
  · linarith
  · linarith [(I i).lo_lt_hi p u]

/-- A banded grid meets both bands up to a direction where a restriction of it does. -/
theorem MeetsBands.of_reindex {I : IntervalGrid k d.len} (hI : IsBanded I)
    {g : ∀ i, Fin (k' i + 1) →o Fin (k i + 1)} {f : c ⟶ d} :
    ∀ {m : ℕ}, m ≤ j → MeetsBands m (I.reindex g f) → MeetsBands m I
  | 0, _, _ => fun _ hi ↦ absurd hi (Nat.not_lt_zero _)
  | m + 1, hm, h => fun i hi s ↦ by
    have ih : MeetsBands m I :=
      of_reindex hI (Nat.le_of_succ_le hm) fun i' hi' ↦ h i' (hi'.trans (Nat.lt_succ_self _))
    rcases Nat.lt_succ_iff_lt_or_eq.1 hi with hlt | rfl
    · exact ih i hlt s
    have hij : (i : ℕ) < j := hm
    obtain ⟨h₀, h₁⟩ := h i hi (Classical.arbitrary _)
    refine ⟨hI.le_quarter hij ih 0 (((I i).monotone_hi _ (Fin.zero_le _)).trans h₀) s, ?_⟩
    refine (hI i hij ih (Fin.last _) s).resolve_left fun h' ↦ ?_
    have := hI.le_quarter hij ih (Fin.last _) h'
      (TopologicalSimplex.map f (Classical.arbitrary _))
    have e := (I i).monotone_lo (TopologicalSimplex.map f (Classical.arbitrary _))
      (Fin.le_last (g i (Fin.last _)))
    linarith [(I i).lo_lt_hi (Fin.last _) (TopologicalSimplex.map f (Classical.arbitrary _)),
      h₁.trans e]

theorem IsBanded.reindex {I : IntervalGrid k d.len} (hI : IsBanded I)
    (g : ∀ i, Fin (k' i + 1) →o Fin (k i + 1)) (f : c ⟶ d) : IsBanded (I.reindex g f) :=
  fun i hi hm p s ↦
    hI i hi (MeetsBands.of_reindex hI hi.le hm) (g i p) (TopologicalSimplex.map f s)

/-- Grids with the first `j` directions banded and, where both bands are met in each of them, a
profile in the next two directions. -/
structure PlanarGrid (j r : ℕ) (k : Fin (r + 2 + j) → ℕ) (l : ℕ) where
  /-- The grid. -/
  grid : IntervalGrid k l
  banded : IsBanded grid
  /-- The profile. -/
  profile : MeetsBothBands grid →
    PlanarProfile (grid (planarFst j r)) (grid (planarSnd j r))

theorem PlanarGrid.ext {P Q : PlanarGrid j r k l} (h : P.grid = Q.grid)
    (hw : ∀ hP hQ, (P.profile hP).width = (Q.profile hQ).width)
    (hf : ∀ hP hQ, (P.profile hP).fn = (Q.profile hQ).fn) : P = Q := by
  obtain ⟨I, hI, p⟩ := P
  obtain ⟨I', hI', p'⟩ := Q
  obtain rfl : I = I' := h
  obtain rfl : p = p' := funext fun hm ↦ PlanarProfile.ext (hw hm hm) (hf hm hm)
  rfl

/-- Restriction of a planar grid. -/
noncomputable def PlanarGrid.reindex (P : PlanarGrid j r k d.len)
    (g : ∀ i, Fin (k' i + 1) →o Fin (k i + 1)) (f : c ⟶ d) : PlanarGrid j r k' c.len where
  grid := P.grid.reindex g f
  banded := P.banded.reindex g f
  profile h := (P.profile (MeetsBands.of_reindex P.banded le_rfl h)).reindex _ _ f

theorem PlanarGrid.reindex_id (P : PlanarGrid j r k c.len) :
    P.reindex (fun _ ↦ OrderHom.id) (𝟙 c) = P :=
  PlanarGrid.ext P.grid.reindex_id
    (fun _ _ ↦ ContinuousMap.ext fun s ↦ by simp [reindex, PlanarProfile.reindex])
    fun _ _ ↦ funext fun x ↦ by simp [reindex, PlanarProfile.reindex]

theorem PlanarGrid.reindex_reindex (P : PlanarGrid j r k d.len)
    (g : ∀ i, Fin (k' i + 1) →o Fin (k i + 1)) (f : c ⟶ d)
    (g' : ∀ i, Fin (k'' i + 1) →o Fin (k' i + 1)) (f' : e ⟶ c) :
    (P.reindex g f).reindex g' f' = P.reindex (fun i ↦ (g i).comp (g' i)) (f' ≫ f) :=
  PlanarGrid.ext (P.grid.reindex_reindex g f g' f')
    (fun _ _ ↦ ContinuousMap.ext fun s ↦ by simp [reindex, PlanarProfile.reindex])
    fun _ _ ↦ funext fun x ↦ by simp [reindex, PlanarProfile.reindex]

/-- The multi-simplicial space of planar grids. -/
noncomputable def planarGrids (j r : ℕ) : MultiSimplicialSpace.{0} (r + 2 + j) where
  obj v :=
    { obj := fun L ↦ PlanarGrid j r (fun i ↦ (v.unop i).len) L.unop.len
      map := fun f ↦ ↾fun P ↦ P.reindex (fun _ ↦ OrderHom.id) f.unop
      map_id := fun _ ↦ ConcreteCategory.hom_ext _ _ fun P ↦ P.reindex_id
      map_comp := fun f f' ↦ ConcreteCategory.hom_ext _ _ fun P ↦
        (P.reindex_reindex (fun _ ↦ OrderHom.id) f.unop (fun _ ↦ OrderHom.id) f'.unop).symm }
  map u :=
    { app := fun L ↦ ↾fun P ↦ P.reindex (fun i ↦ (u.unop i).toOrderHom) (𝟙 _)
      naturality := fun _ _ f ↦ ConcreteCategory.hom_ext _ _ fun P ↦ by
        refine ((P.reindex_reindex (fun _ ↦ OrderHom.id) f.unop
          (fun i ↦ (u.unop i).toOrderHom) (𝟙 _)).trans ?_).trans
          (P.reindex_reindex (fun i ↦ (u.unop i).toOrderHom) (𝟙 _)
            (fun _ ↦ OrderHom.id) f.unop).symm
        rw [Category.id_comp, Category.comp_id]
        rfl }
  map_id _ := NatTrans.ext (funext fun _ ↦ ConcreteCategory.hom_ext _ _ fun P ↦ P.reindex_id)
  map_comp u v := NatTrans.ext (funext fun _ ↦ ConcreteCategory.hom_ext _ _ fun P ↦
    (P.reindex_reindex (fun i ↦ (u.unop i).toOrderHom) (𝟙 _)
      (fun i ↦ (v.unop i).toOrderHom) (𝟙 _)).symm)

end Canon.Bordism
