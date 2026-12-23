/-
The colourings of the strands of a drawn diagram on the edges between the events of its sweep.
-/
import Canon.Lemmas.LinkPoly.FoamEvaluation.LadderOrientation
import Canon.Lemmas.LinkPoly.FoamEvaluation.QuantumValue.StrandSum
import Canon.Lemmas.QuantumInvariant.Proofs.ContourSweep.DrawnSweep
import Canon.Lemmas.QuantumInvariant.Proofs.SweepStateSum.Sum

/-!
# Colourings of the edges of a sweep

The letters on the strands of a drawn diagram change only at the crossings, so that they are given
by the letters after each event of a sweep.

## Main results

* `GlFoam.DrawnSweep.eval₂_colouredMOYInvariant`: the coloured invariant as a sum over the
  colourings of the edges of a sweep.
-/

namespace GlFoam

open Set Canon.BeadCalculus.Sweep
open scoped Manifold

variable {D : DrawnDiagram} {n : ℕ}
  {L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n}
  {h : (ℝ × ℝ) ≃ₜ (ℝ × ℝ)}

namespace HalfTimes

variable (S : HalfTimes D L h) {x y : Fin D.numEdges × Bool}

/-- A half in which another one starts is that one. -/
theorem eq_of_start_mem (hxy : S.comp x.1 = S.comp y.1) {z : ℤ}
    (hz : S.start y + z ∈ Ico (S.start x) (S.stop x)) : x = y :=
  (S.existsUnique_half (S.comp y.1) (S.start y)).unique ⟨hxy, z, hz⟩
    ⟨rfl, 0, by simp [S.start_lt_stop]⟩

theorem eq_of_start_eq (hxy : S.comp x.1 = S.comp y.1) {z : ℤ} (hz : S.start y + z = S.start x) :
    x = y :=
  S.eq_of_start_mem hxy ⟨hz.ge, hz.trans_lt (S.start_lt_stop x)⟩

/-- No half starts inside a half. -/
theorem start_notMem_Ioo (hxy : S.comp x.1 = S.comp y.1) (z : ℤ) :
    S.start y + z ∉ Ioo (S.start x) (S.stop x) := by
  intro hz
  obtain rfl := S.eq_of_start_mem hxy (Ioo_subset_Ico_self hz)
  have h1 : S.start x + 1 ≤ S.stop x := by
    have h2 : (0 : ℝ) < z := by linarith [hz.1]
    have h3 : (1 : ℝ) ≤ z := by exact_mod_cast h2
    linarith [hz.2]
  have h2 : x = D.nextHalf x := by
    refine S.eq_of_start_mem (S.comp_nextHalf x).symm
      (z := -⌊S.start (D.nextHalf x) - S.start x⌋) ?_
    have h3 := Int.floor_le (S.start (D.nextHalf x) - S.start x)
    have h4 := Int.lt_floor_add_one (S.start (D.nextHalf x) - S.start x)
    push_cast
    constructor <;> linarith
  rcases x with ⟨e, _ | _⟩
  · exact Bool.noConfusion (congrArg Prod.snd h2)
  · exact Bool.noConfusion (congrArg Prod.snd h2)

end HalfTimes

namespace DrawnSweep

variable {S : HalfTimes D L h} (W : DrawnSweep S) {e e' : Ev W.N} {x : Fin D.numEdges × Bool}

/-- Events at one place are equal. -/
theorem eq_of_time_eq (he : e.1 = e'.1) {z : ℤ} (hz : W.time e = W.time e' + z) : e = e' := by
  obtain ⟨a, ha⟩ := W.time_eq e
  obtain ⟨b, hb⟩ := W.time_eq e'
  refine W.half_injective (S.eq_of_start_eq (z := b + z - a) ?_ ?_)
  · rw [W.comp_half, W.comp_half, he]
  · push_cast
    linarith

/-- The edge at a parameter is unique. -/
theorem eq_of_mem_Ico (he : e.1 = e'.1) {t : ℝ} {z z' : ℤ}
    (h₁ : t + z ∈ Ico (W.time e) (W.next e)) (h₂ : t + z' ∈ Ico (W.time e') (W.next e')) :
    e = e' := by
  have h₃ := W.notMem_Ioo e e' he.symm (z - z')
  have h₄ := W.notMem_Ioo e' e he (z' - z)
  simp only [mem_Ioo, not_and, not_lt, Int.cast_sub] at h₃ h₄
  refine W.eq_of_time_eq he (z := z - z') ?_
  push_cast
  refine le_antisymm ?_ ?_
  · by_contra! h5
    have := h₄ (by linarith)
    linarith [h₁.1, h₁.2, h₂.1, h₂.2]
  · by_contra! h5
    have := h₃ (by linarith)
    linarith [h₁.1, h₁.2, h₂.1, h₂.2]

/-- Every parameter lies on an edge. -/
theorem exists_mem_Ico (i : Fin n) (t : ℝ) :
    ∃ e : Ev W.N, e.1 = i ∧ ∃ z : ℤ, t + z ∈ Ico (W.time e) (W.next e) := by
  obtain ⟨e, he, hmax⟩ := (Finset.univ.filter fun e : Ev W.N => e.1 = i).exists_max_image
    (fun e => W.time e + ⌊t - W.time e⌋) ⟨⟨i, 0, W.N_pos i⟩, by simp⟩
  rw [Finset.mem_filter] at he
  refine ⟨e, he.2, -⌊t - W.time e⌋, ?_, ?_⟩
  · push_cast
    linarith [Int.floor_le (t - W.time e)]
  · by_contra! h1
    obtain ⟨z, hz⟩ := W.next_eq e
    push_cast at h1
    have h2 : z + ⌊t - W.time e⌋ ≤ ⌊t - W.time (succEv e)⌋ := by
      rw [Int.le_floor]
      push_cast
      linarith
    have h3 := hmax (succEv e) (Finset.mem_filter.2 ⟨Finset.mem_univ _, he.2⟩)
    have h4 : (z : ℝ) + ⌊t - W.time e⌋ ≤ ⌊t - W.time (succEv e)⌋ := by exact_mod_cast h2
    linarith [W.lt_next e]

/-- The edge on which a half starts. -/
noncomputable def edgeAt (x : Fin D.numEdges × Bool) : Ev W.N :=
  (W.exists_mem_Ico (S.comp x.1) (S.start x)).choose

theorem edgeAt_fst (x : Fin D.numEdges × Bool) : (W.edgeAt x).1 = S.comp x.1 :=
  (W.exists_mem_Ico (S.comp x.1) (S.start x)).choose_spec.1

theorem exists_start_mem (x : Fin D.numEdges × Bool) :
    ∃ z : ℤ, S.start x + z ∈ Ico (W.time (W.edgeAt x)) (W.next (W.edgeAt x)) :=
  (W.exists_mem_Ico (S.comp x.1) (S.start x)).choose_spec.2

theorem edgeAt_half (e : Ev W.N) : W.edgeAt (W.half e) = e := by
  obtain ⟨z, hz⟩ := W.exists_start_mem (W.half e)
  obtain ⟨a, ha⟩ := W.time_eq e
  refine W.eq_of_mem_Ico ((W.edgeAt_fst _).trans (W.comp_half e)) hz (z' := a) ?_
  rw [← ha]
  exact ⟨le_rfl, W.lt_next e⟩

/-- An edge goes on to the end of a half that starts on it. -/
theorem stop_le_next {z : ℤ} (he : e.1 = S.comp x.1)
    (hz : S.start x + z ∈ Ico (W.time e) (W.next e)) : S.stop x + z ≤ W.next e := by
  by_contra! h1
  obtain ⟨a, ha⟩ := W.next_eq e
  obtain ⟨b, hb⟩ := W.time_eq (succEv e)
  refine S.start_notMem_Ioo (x := x) (y := W.half (succEv e)) ?_ (b + a - z) ?_
  · rw [W.comp_half]
    exact he.symm
  · push_cast
    constructor <;> linarith [hz.2]

/-- If no event follows a half, the next one starts on the same edge. -/
theorem exists_start_nextHalf_mem (hx : D.nextHalf x ∉ range W.half) {z : ℤ}
    (hz : S.start x + z ∈ Ico (W.time (W.edgeAt x)) (W.next (W.edgeAt x))) :
    ∃ z' : ℤ, S.start x + z < S.start (D.nextHalf x) + z' ∧
      S.start (D.nextHalf x) + z' ∈ Ico (W.time (W.edgeAt x)) (W.next (W.edgeAt x)) := by
  obtain ⟨a, ha⟩ := S.start_nextHalf x
  have h1 : S.start (D.nextHalf x) + ((z - a : ℤ) : ℝ) = S.stop x + z := by
    push_cast
    linarith
  have h2 := S.start_lt_stop x
  refine ⟨z - a, by linarith, ?_⟩
  rw [h1]
  refine ⟨hz.1.trans (by linarith), (W.stop_le_next (W.edgeAt_fst x) hz).lt_of_ne fun h3 => hx ?_⟩
  obtain ⟨b, hb⟩ := W.next_eq (W.edgeAt x)
  obtain ⟨c, hc⟩ := W.time_eq (succEv (W.edgeAt x))
  refine ⟨succEv (W.edgeAt x), S.eq_of_start_eq (z := z - a - b - c) ?_ ?_⟩
  · rw [W.comp_half, S.comp_nextHalf]
    exact W.edgeAt_fst x
  · push_cast
    linarith

/-- The edge changes only at events. -/
theorem edgeAt_nextHalf (hx : D.nextHalf x ∉ range W.half) :
    W.edgeAt (D.nextHalf x) = W.edgeAt x := by
  obtain ⟨z, hz⟩ := W.exists_start_mem x
  obtain ⟨z', hz'⟩ := W.exists_start_mem (D.nextHalf x)
  obtain ⟨z'', -, h1⟩ := W.exists_start_nextHalf_mem hx hz
  refine W.eq_of_mem_Ico ?_ hz' h1
  rw [W.edgeAt_fst, W.edgeAt_fst, S.comp_nextHalf]

/-- A half before an event lies on the edge before that event. -/
theorem edgeAt_of_nextHalf_eq (hx : D.nextHalf x = W.half e) : W.edgeAt x = predEv e := by
  obtain ⟨z, hz⟩ := W.exists_start_mem x
  obtain ⟨a, ha⟩ := S.start_nextHalf x
  obtain ⟨b, hb⟩ := W.time_eq e
  obtain ⟨c, hc⟩ := W.next_eq (W.edgeAt x)
  have he : e.1 = (W.edgeAt x).1 := by
    rw [W.edgeAt_fst, ← W.comp_half, ← hx, S.comp_nextHalf]
  have h1 := W.notMem_Ioo (W.edgeAt x) e he (z - a - b)
  have h2 := W.stop_le_next (W.edgeAt_fst x) hz
  rw [← hx] at hb
  simp only [mem_Ioo, not_and, not_lt, Int.cast_sub] at h1
  have h3 := h1 (by linarith [hz.1, S.start_lt_stop x])
  refine eq_predEv (W.eq_of_time_eq (z := z - a - b - c) he.symm ?_)
  push_cast
  linarith

/-- A function on the halves that changes only at events is given by its values there. -/
theorem apply_half_edgeAt {α : Type*} {f : Fin D.numEdges × Bool → α}
    (hf : ∀ x, D.nextHalf x ∉ range W.half → f (D.nextHalf x) = f x) (x : Fin D.numEdges × Bool) :
    f (W.half (W.edgeAt x)) = f x := by
  classical
  by_contra hx
  obtain ⟨x, hx, hmin⟩ := Finset.exists_min_image {x | f (W.half (W.edgeAt x)) ≠ f x}
    (fun x => Int.fract (S.start x - W.time (W.edgeAt x))) ⟨x, by simpa using hx⟩
  replace hx := (Finset.mem_filter.1 hx).2
  obtain ⟨y, rfl, -⟩ := D.exists_nextHalf_eq x
  have hy : D.nextHalf y ∉ range W.half := by
    rintro ⟨e, he⟩
    rw [← he, W.edgeAt_half] at hx
    exact hx rfl
  have he := W.edgeAt_nextHalf hy
  have h1 := hmin y (Finset.mem_filter.2 ⟨Finset.mem_univ _, by rwa [he, hf y hy] at hx⟩)
  obtain ⟨z, hz⟩ := W.exists_start_mem y
  obtain ⟨z', h2, hz'⟩ := W.exists_start_nextHalf_mem hy hz
  have h3 := W.notMem_Ioo (W.edgeAt y) (W.edgeAt y) rfl 1
  simp only [mem_Ioo, not_and, not_lt, Int.cast_one] at h3
  have h4 : ∀ {t : ℝ} {m : ℤ}, t + m ∈ Ico (W.time (W.edgeAt y)) (W.next (W.edgeAt y)) →
      Int.fract (t - W.time (W.edgeAt y)) = t + m - W.time (W.edgeAt y) := fun {t m} hm => by
    refine Int.fract_eq_iff.2 ⟨by linarith [hm.1], by linarith [hm.2, h3 (by linarith)], -m, ?_⟩
    push_cast
    ring
  rw [he, h4 hz, h4 hz'] at h1
  linarith

/-- A colouring of the strands is given by the letters after the events. -/
theorem _root_.GlFoam.DrawnDiagram.IsStrandColouring.apply_half_edgeAt {M : ℕ}
    {χ : Fin D.numEdges × Bool → Finset (Fin M)} (hχ : D.IsStrandColouring χ)
    (x : Fin D.numEdges × Bool) : χ (W.half (W.edgeAt x)) = χ x := by
  refine W.apply_half_edgeAt (fun x hx => ?_) x
  rcases x with ⟨e, _ | _⟩
  · exact hχ.plain e (by_contra fun h => hx ((W.mem_range_half_true e).2 h))
  · exact hχ.follow e

theorem colour_half_edgeAt (x : Fin D.numEdges × Bool) :
    D.colour (W.half (W.edgeAt x)).1 = D.colour x.1 := by
  refine W.apply_half_edgeAt (f := fun x => D.colour x.1) (fun x _ => ?_) x
  rcases x with ⟨e, _ | _⟩
  · rfl
  · exact D.colour_next e _ (D.tail_succEdge e)

/-- The extrema start first halves. -/
theorem kind_eq_none_iff : W.picture.kind e = none ↔ (W.half e).2 = false := by
  refine ⟨fun he => ?_, fun he => ?_⟩
  · by_contra h1
    have h2 : W.half e = ((W.half e).1, true) := Prod.ext rfl (by simpa using h1)
    have h3 := (W.mem_range_half_true (W.half e).1).1 ⟨e, h2⟩
    simp only [DrawnDiagram.IsPlain, not_forall, not_and_or, not_not] at h3
    obtain ⟨c, h3 | h3⟩ := h3
    · simpa [he] using (W.kind_eq e c true).2 (h2.trans (by simp [h3]))
    · simpa [he] using (W.kind_eq e c false).2 (h2.trans (by simp [h3]))
  · by_contra h1
    obtain ⟨⟨c, o⟩, h2⟩ := Option.ne_none_iff_exists'.1 h1
    simp [(W.kind_eq e c o).1 h2] at he

/-- The colourings of the edges of a sweep by letters: they change only at crossings. -/
def IsEdgeColouring {M : ℕ} (μ : Ev W.N → Finset (Fin M)) : Prop :=
  (∀ e, (μ e).card = D.colour (W.half e).1) ∧ ∀ e, W.picture.kind e = none → μ e = μ (predEv e)

variable {W} {M : ℕ}

theorem isEdgeColouring_half {χ : Fin D.numEdges × Bool → Finset (Fin M)}
    (hχ : D.IsStrandColouring χ) : W.IsEdgeColouring fun e => χ (W.half e) := by
  refine ⟨fun e => hχ.card _, fun e he => ?_⟩
  obtain ⟨y, hy, -⟩ := D.exists_nextHalf_eq (W.half e)
  have h1 := W.kind_eq_none_iff.1 he
  dsimp only
  rw [← W.edgeAt_of_nextHalf_eq hy, hχ.apply_half_edgeAt, ← hy]
  rcases y with ⟨x, _ | _⟩
  · rw [← hy] at h1
    exact absurd h1 (by simp [DrawnDiagram.nextHalf])
  · exact hχ.follow x

theorem IsEdgeColouring.isStrandColouring {μ : Ev W.N → Finset (Fin M)} (hμ : W.IsEdgeColouring μ) :
    D.IsStrandColouring fun x => μ (W.edgeAt x) where
  card x := (hμ.1 _).trans (W.colour_half_edgeAt x)
  plain e he := congrArg μ
    (W.edgeAt_nextHalf (x := (e, false)) fun h => (W.mem_range_half_true e).1 h he)
  follow e := by
    by_cases he : D.nextHalf (e, true) ∈ range W.half
    · obtain ⟨p, hp⟩ := he
      have h1 := W.edgeAt_half p
      rw [hp] at h1
      have h2 := hμ.2 p (W.kind_eq_none_iff.2 (by rw [hp]; rfl))
      rw [← W.edgeAt_of_nextHalf_eq hp.symm, ← h1] at h2
      exact h2
    · exact congrArg μ (W.edgeAt_nextHalf he)

variable (W)

/-- Every crossing is passed at two events of a sweep, by its left and by its right strand. -/
theorem exists_strand_events : ∃ l r : Fin D.numCrossings → Ev W.N,
    (∀ c, W.half (l c) = (D.leftStrand c, true)) ∧ ∀ c, W.half (r c) = (D.rightStrand c, true) := by
  have h1 : ∀ c, (D.leftStrand c, true) ∈ range W.half ∧ (D.rightStrand c, true) ∈ range W.half :=
    fun c => by
      simp only [W.mem_range_half_true, DrawnDiagram.IsPlain, not_forall, not_and_or, not_not]
      rcases D.strands c with ⟨-, h1, h2⟩ | ⟨-, h1, h2⟩ <;> rw [h1, h2]
      exacts [⟨⟨c, .inl rfl⟩, ⟨c, .inr rfl⟩⟩, ⟨⟨c, .inr rfl⟩, ⟨c, .inl rfl⟩⟩]
  choose l hl using fun c => (h1 c).1
  choose r hr using fun c => (h1 c).2
  exact ⟨l, r, hl, hr⟩

variable {W} {l r : Fin D.numCrossings → Ev W.N}

open Classical in
/-- The left strand of a crossing passes over if the crossing is positive. -/
theorem kind_left (hl : ∀ c, W.half (l c) = (D.leftStrand c, true)) (c : Fin D.numCrossings) :
    W.picture.kind (l c) = some (c, decide (D.IsPositive c)) := by
  rw [W.kind_eq, hl]
  rcases D.strands c with ⟨h, h1, -⟩ | ⟨h, h1, -⟩ <;> simp [h, h1]

open Classical in
/-- The right strand of a crossing passes over if the crossing is negative. -/
theorem kind_right (hr : ∀ c, W.half (r c) = (D.rightStrand c, true)) (c : Fin D.numCrossings) :
    W.picture.kind (r c) = some (c, !decide (D.IsPositive c)) := by
  rw [W.kind_eq, hr]
  rcases D.strands c with ⟨h, -, h1⟩ | ⟨h, -, h1⟩ <;> simp [h, h1]

open Classical in
/-- The strand from the lower left is the left strand if both point up or both point down. -/
theorem leftOver_eq_beq (hl : ∀ c, W.half (l c) = (D.leftStrand c, true))
    (hr : ∀ c, W.half (r c) = (D.rightStrand c, true)) (c : Fin D.numCrossings) :
    W.picture.leftOver c =
      (decide (D.IsPositive c) == (W.picture.up (l c) == W.picture.up (r c))) := by
  have h1 := W.up_eq (l c)
  have h2 := W.up_eq (r c)
  have h3 := W.leftOver_eq c
  rw [hl] at h1
  rw [hr] at h2
  rw [Bool.eq_iff_iff, h3]
  rcases D.strands c with ⟨h, h4, h5⟩ | ⟨h, h4, h5⟩ <;> rw [h4] at h1 <;> rw [h5] at h2 <;>
    cases h6 : W.picture.up (l c) <;> cases h7 : W.picture.up (r c) <;> simp_all

variable (W)

open Classical in
/-- **The coloured invariant as a state sum on a sweep.**  At `q = v⁻¹` the invariant is a sum over
the colourings of the edges between the events by sets of letters; `l c` and `r c` are the events
at which the strands pass the crossing `c` that come from the left and from the right when both
point up. -/
theorem eval₂_colouredMOYInvariant {K : Type*} [Field K] (v : Kˣ)
    (hl : ∀ c, W.half (l c) = (D.leftStrand c, true))
    (hr : ∀ c, W.half (r c) = (D.rightStrand c, true)) :
    LaurentPolynomial.eval₂ (Int.castRingHom K) v⁻¹ (D.colouredMOYInvariant M) =
      ∑ μ : Ev W.N → Finset (Fin M) with W.IsEdgeColouring μ,
        ((v ^ (-∑ e with W.picture.kind e = none,
            letterWeight (μ e) * W.picture.turn e) : Kˣ) : K) *
          ∏ c, (((v ^ ((letterWeight (μ (l c)) - letterWeight (μ (predEv (l c)))) *
              if !W.picture.up (l c) && W.picture.up (r c) then 1 else 0) : Kˣ) : K) *
            ladderSum v (D.crossingSign c) (μ (predEv (l c))) (μ (predEv (r c))) (μ (r c))
              (μ (l c))) := by
  rw [D.eval₂_colouredMOYInvariant]
  refine Finset.sum_nbij' (fun χ e => χ (W.half e)) (fun μ x => μ (W.edgeAt x)) (fun χ hχ => ?_)
    (fun μ hμ => ?_) (fun χ hχ => ?_) (fun μ hμ => ?_) (fun χ hχ => ?_)
  · exact Finset.mem_filter.2 ⟨Finset.mem_univ _, isEdgeColouring_half (Finset.mem_filter.1 hχ).2⟩
  · exact Finset.mem_filter.2 ⟨Finset.mem_univ _, (Finset.mem_filter.1 hμ).2.isStrandColouring⟩
  · exact funext fun x => (Finset.mem_filter.1 hχ).2.apply_half_edgeAt W x
  · exact funext fun e => congrArg μ (W.edgeAt_half e)
  · replace hχ := (Finset.mem_filter.1 hχ).2
    have h1 : ∀ {e x}, W.half e = (x, true) → χ (W.half (predEv e)) = χ (x, false) := by
      intro e x he
      rw [← W.edgeAt_of_nextHalf_eq (x := (x, false)) he.symm, hχ.apply_half_edgeAt]
    have h2 : ∀ c, passage (D.dir (D.leftStrand c)) (D.dir (D.rightStrand c)) =
        if !W.picture.up (l c) && W.picture.up (r c) then 1 else 0 := fun c => by
      have hpos : 0 < planeCross (D.dir (D.leftStrand c)) (D.dir (D.rightStrand c)) :=
        D.det2_strands_pos c
      have hup := W.up_eq (l c)
      have hup' := W.up_eq (r c)
      rw [hl] at hup
      rw [hr] at hup'
      by_cases h3 : PointsDown (D.dir (D.leftStrand c)) <;>
        by_cases h4 : PointsDown (D.dir (D.rightStrand c)) <;>
        simp_all [passage, hpos.not_gt]
    have h3 : ∑ e with W.picture.kind e = none, letterWeight (χ (W.half e)) * W.picture.turn e =
        ∑ x, letterWeight (χ (x, true)) * passage (D.dir x) (D.dir (D.succEdge x)) := by
      have h4 : ∀ e, W.picture.kind e = none →
          W.half e = (D.succEdge (D.succEdge.symm (W.half e).1), false) := fun e he =>
        Prod.ext (D.succEdge.apply_symm_apply _).symm (W.kind_eq_none_iff.1 he)
      refine Finset.sum_of_injOn (fun e => D.succEdge.symm (W.half e).1) (fun e he e' he' hee => ?_)
        (by simp) (fun x _ hx => ?_) fun e he => ?_
      · refine W.half_injective ?_
        rw [h4 e (by simpa using he), h4 e' (by simpa using he')]
        exact congrArg (fun x => (D.succEdge x, false)) hee
      · have h5 : PointsDown (D.dir x) ↔ PointsDown (D.dir (D.succEdge x)) := by
          by_contra h5
          obtain ⟨e, he⟩ := (W.mem_range_half_false x).2 h5
          exact hx ⟨e, by simp [W.kind_eq_none_iff, he], by simp [he]⟩
        rw [passage, if_neg fun h => h.2.1 (h5.1 h.1), if_neg fun h => h.1 (h5.2 h.2.1), mul_zero]
      · have h5 := h4 e (Finset.mem_filter.1 he).2
        rw [W.turn_eq e _ h5, ← hχ.follow, ← h5]
    simp only [h1 (hl _), h1 (hr _), hl, hr, h2, h3]

end DrawnSweep

end GlFoam
