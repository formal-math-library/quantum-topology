/-
A window of a closed tangle crossed by graphs over the height.
-/
import Canon.Lemmas.Tangle.GraphBraid.Levels
import Canon.Lemmas.Tangle.WordBranches
import Mathlib.Data.Fin.Tuple.Sort

/-!
# Windows crossed by graphs

In a window in which a closed tangle consists of finitely many graphs over the height, the levels
read the directions of the graphs from left to right, and crossings at different heights give the
word of the window.

## Main definitions

* `SkeinStructure.NullType.IsGraphBand`: the strands of the window.

## Main results

* `SkeinStructure.NullType.IsGraphBand.isLevelWord`,
  `SkeinStructure.NullType.IsGraphBand.exists_isLevelWord`,
  `SkeinStructure.NullType.IsGraphBand.isWordIn`.
-/

open Set Autonomous.WordCat TangleB

namespace SkeinStructure.NullType

variable {k N : ℕ}

/-- In the window from `x₀` to `x₁` over the heights from `e₀` to `e₁` the tangle consists of the
points `(x, y, z)` with `(x, y) = P i z`, strictly inside, moving up or down as `d i` is false or
true, with the slope `dx / dz = S i z`. -/
structure IsGraphBand (T : TangleB 0 k) (x₀ x₁ e₀ e₁ : ℝ) (P : Fin N → ℝ → ℝ × ℝ)
    (S : Fin N → ℝ → ℝ) (d : Fin N → Bool) : Prop where
  /-- The graphs lie strictly inside the window. -/
  inside : ∀ z ∈ Icc e₀ e₁, ∀ i, x₀ < (P i z).1 ∧ (P i z).1 < x₁
  /-- The points of the graphs are points of the tangle. -/
  mem : ∀ z ∈ Icc e₀ e₁, ∀ i, ∃ j ∈ T.jets, j.1 = ((P i z).1, (P i z).2, z)
  /-- The tangle has no other points in the window; its velocity follows the graph. -/
  jet : ∀ z ∈ Icc e₀ e₁, ∀ j ∈ T.jets, j.1.2.2 = z → j.1.1 ∈ Icc x₀ x₁ →
    ∃ i, j.1 = ((P i z).1, (P i z).2, z) ∧
      j.2.2.2 ≠ 0 ∧ (j.2.2.2 < 0 ↔ d i = true) ∧ j.2.1 / j.2.2.2 = S i z
  /-- Different graphs are disjoint. -/
  disjoint : ∀ z ∈ Icc e₀ e₁, ∀ i l, P i z = P l z → i = l

namespace IsGraphBand

variable {T : TangleB 0 k} {x₀ x₁ e₀ e₁ z : ℝ} {P : Fin N → ℝ → ℝ × ℝ} {S : Fin N → ℝ → ℝ}
  {d : Fin N → Bool}

/-- The velocity at a point of a graph. -/
theorem exists_jet (h : IsGraphBand T x₀ x₁ e₀ e₁ P S d) (hz : z ∈ Icc e₀ e₁) (i : Fin N) :
    ∃ j ∈ T.jets, j.1 = ((P i z).1, (P i z).2, z) ∧ j.2.2.2 ≠ 0 ∧
      (j.2.2.2 < 0 ↔ d i = true) ∧ j.2.1 / j.2.2.2 = S i z := by
  obtain ⟨j, hj, e⟩ := h.mem z hz i
  obtain ⟨l, e', hne, hneg, hsl⟩ := h.jet z hz j hj (congrArg (fun p => p.2.2) e)
    (by rw [e]; exact Ioo_subset_Icc_self (h.inside z hz i))
  obtain rfl : i = l := h.disjoint z hz i l (by
    rw [e] at e'
    simp only [Prod.mk.injEq, and_true] at e'
    exact Prod.ext e'.1 e'.2)
  exact ⟨j, hj, e, hne, hneg, hsl⟩

/-- **The sign word of a part of a level of the window.** -/
theorem isStrandWord (h : IsGraphBand T x₀ x₁ e₀ e₁ P S d) (hz : z ∈ Icc e₀ e₁) {u v : ℝ}
    (hu : x₀ ≤ u) (hv : v ≤ x₁) {σ : List (Fin N)}
    (hσ : σ.Pairwise fun i l => (P i z).1 < (P l z).1)
    (hmem : ∀ i, i ∈ σ ↔ u < (P i z).1 ∧ (P i z).1 < v) :
    T.IsStrandWord u v z (σ.map d) := by
  choose J hJ hJe hJne hJd _ using fun i => h.exists_jet hz i
  refine ⟨σ.map J, fun j => ?_, List.pairwise_map.2 (hσ.imp fun h' => by rwa [hJe, hJe]),
    fun j hj => ?_, ?_⟩
  · rw [List.mem_map]
    refine ⟨?_, ?_⟩
    · rintro ⟨i, hi, rfl⟩
      exact ⟨hJ i, by rw [hJe], by rw [hJe]; exact ((hmem i).1 hi).1,
        by rw [hJe]; exact ((hmem i).1 hi).2⟩
    · rintro ⟨hj, hjz, hx⟩
      obtain ⟨i, e, -⟩ := h.jet z hz j hj hjz
        ⟨hu.trans hx.1.le, hx.2.le.trans hv⟩
      refine ⟨i, (hmem i).2 (by rwa [e] at hx), T.jets_ext (hJ i) hj (by rw [hJe, e])⟩
  · obtain ⟨i, -, rfl⟩ := List.mem_map.1 hj
    exact hJne i
  · rw [jetSigns, List.map_map]
    refine List.map_congr_left fun i _ => ?_
    have := hJd i
    cases hd : d i <;> simp_all

/-- No point of the band lies over an end of the window. -/
theorem isClearLevel (h : IsGraphBand T x₀ x₁ e₀ e₁ P S d) (hz : z ∈ Icc e₀ e₁) (hx : x₀ ≤ x₁) :
    T.IsClearLevel x₀ x₁ z := fun j hj hjz => by
  have key : ∀ e ∈ Icc x₀ x₁, j.1.1 = e → ∃ i, (P i z).1 = e := fun e he hje => by
    obtain ⟨i, e', -⟩ := h.jet z hz j hj hjz (by rwa [hje])
    exact ⟨i, by rwa [e'] at hje⟩
  refine ⟨fun e => ?_, fun e => ?_⟩
  · obtain ⟨i, hi⟩ := key x₀ ⟨le_rfl, hx⟩ e
    exact (h.inside z hz i).1.ne' hi
  · obtain ⟨i, hi⟩ := key x₁ ⟨hx, le_rfl⟩ e
    exact (h.inside z hz i).2.ne hi

/-- **The word of a level of the window.** -/
theorem isLevelWord (h : IsGraphBand T x₀ x₁ e₀ e₁ P S d) (hz : z ∈ Icc e₀ e₁) (hx : x₀ ≤ x₁)
    {σ : List (Fin N)} (hσ : σ.Pairwise fun i l => (P i z).1 < (P l z).1) (hall : ∀ i, i ∈ σ) :
    T.IsLevelWord x₀ x₁ z (σ.map d) :=
  ⟨h.isClearLevel hz hx, h.isStrandWord hz le_rfl le_rfl hσ fun i =>
    ⟨fun _ => h.inside z hz i, fun _ => hall i⟩⟩

/-- A level of the window over which the graphs lie apart is regular. -/
theorem exists_isLevelWord (h : IsGraphBand T x₀ x₁ e₀ e₁ P S d) (hz : z ∈ Icc e₀ e₁)
    (hx : x₀ ≤ x₁) (hinj : ∀ i l, (P i z).1 = (P l z).1 → i = l) :
    ∃ l, T.IsLevelWord x₀ x₁ z l := by
  set f : Fin N → ℝ := fun i => (P i z).1
  have hs : StrictMono (f ∘ Tuple.sort f) := (Tuple.monotone_sort f).strictMono_of_injective
    (Function.Injective.comp (fun i l e => hinj i l e) (Tuple.sort f).injective)
  refine ⟨_, h.isLevelWord hz hx (σ := List.ofFn (Tuple.sort f))
    (List.pairwise_ofFn.2 fun i l hil => hs hil) fun i => ?_⟩
  exact List.mem_ofFn.2 ⟨(Tuple.sort f).symm i, Equiv.apply_symm_apply _ _⟩

/-- **The word of a window of graphs.**  The crossings, by increasing height, each with the graphs
on its left and on its right, give the word. -/
theorem isWordIn (h : IsGraphBand T x₀ x₁ e₀ e₁ P S d) (hx₀₁ : x₀ ≤ x₁)
    (E : List (GraphCrossing N)) (hsorted : E.Pairwise fun e e' => e.height < e'.height)
    (hheight : ∀ e ∈ E, e₀ < e.height ∧ e.height < e₁)
    (hx : ∀ e ∈ E, (P e.over e.height).1 = (P e.under e.height).1 ∧
      (P e.over e.height).2 ≠ (P e.under e.height).2 ∧
      S e.under e.height < S e.over e.height)
    (honly : ∀ e ∈ E, ∀ m, (P m e.height).1 = (P e.over e.height).1 → m = e.over ∨ m = e.under)
    (hleft : ∀ e ∈ E, e.left.Pairwise (fun i l => (P i e.height).1 < (P l e.height).1) ∧
      ∀ i, i ∈ e.left ↔ (P i e.height).1 < (P e.over e.height).1)
    (hright : ∀ e ∈ E, e.right.Pairwise (fun i l => (P i e.height).1 < (P l e.height).1) ∧
      ∀ i, i ∈ e.right ↔ (P e.over e.height).1 < (P i e.height).1)
    (hreg : ∀ z ∈ Icc e₀ e₁, (∀ e ∈ E, e.height ≠ z) →
      ∀ i l, (P i z).1 = (P l z).1 → i = l) :
    T.IsWordIn x₀ x₁ e₀ e₁ [] (E.map fun e => ⟨e.left.map d,
      .box (decide ((P e.over e.height).2 < (P e.under e.height).2), d e.over, d e.under),
      e.right.map d⟩) := by
  refine isWordIn_of_forall₂_isLayerAt (zs := E.map fun e => e.height)
    (List.pairwise_map.2 hsorted) (fun z hz => ?_) ?_ fun z hz hn => ?_
  · obtain ⟨e, he, rfl⟩ := List.mem_map.1 hz
    exact hheight e he
  · rw [List.forall₂_map_left_iff, List.forall₂_map_right_iff]
    refine List.forall₂_same.2 fun e he => ?_
    have hz : e.height ∈ Icc e₀ e₁ := ⟨(hheight e he).1.le, (hheight e he).2.le⟩
    obtain ⟨hin₀, hin₁⟩ := h.inside _ hz e.over
    obtain ⟨hx₁, hy₁, hs₁⟩ := hx e he
    obtain ⟨j, hj, ej, hne, hd, hsl⟩ := h.exists_jet hz e.over
    obtain ⟨j', hj', ej', hne', hd', hsl'⟩ := h.exists_jet hz e.under
    refine ⟨h.isClearLevel hz hx₀₁, (P e.over e.height).1, hin₀, hin₁,
      ⟨j, hj, j', hj', by rw [ej]; rfl, by rw [ej', hx₁]; rfl,
        by rw [ej, ej']; exact hy₁, fun j'' hj'' hq => ?_, hne, hne', by rw [hsl, hsl']; exact hs₁,
        by rw [ej, ej']; exact decide_eq_true_iff, hd.symm, hd'.symm⟩, ?_, ?_⟩
    · obtain ⟨hq1, hq2⟩ := Prod.ext_iff.1 hq
      obtain ⟨m, em, -⟩ := h.jet e.height hz j'' hj'' hq2
        (by rw [show j''.1.1 = (P e.over e.height).1 from hq1]; exact ⟨hin₀.le, hin₁.le⟩)
      rw [ej, ej', em]
      rcases honly e he m (by
        have := (hq1 : j''.1.1 = _)
        rwa [em] at this) with rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr rfl
    · refine h.isStrandWord hz le_rfl hin₁.le (hleft e he).1 fun i => ?_
      rw [(hleft e he).2 i]
      exact ⟨fun hi => ⟨(h.inside _ hz i).1, hi⟩, fun hi => hi.2⟩
    · refine h.isStrandWord hz hin₀.le le_rfl (hright e he).1 fun i => ?_
      rw [(hright e he).2 i]
      exact ⟨fun hi => ⟨hi, (h.inside _ hz i).2⟩, fun hi => hi.1⟩
  · exact h.exists_isLevelWord hz hx₀₁
      (hreg z hz fun e he hez => hn (List.mem_map.2 ⟨e, he, hez⟩))

end IsGraphBand

end SkeinStructure.NullType
