/-
Grid diagrams of movies.
-/
import Canon.Grid.Moves
import Mathlib.Order.Interval.Finset.Fin
import Canon.Lemmas.LowDimensionalTopology.MoveBound.Movie.Basic
import Canon.Lemmas.LowDimensionalTopology.UnknotBound.GridMoves.Reorder

/-!
# Grid diagrams of movies

A grid of a movie has the vertices of the link as its columns, in their order, and the births and
deaths as its rows, in the order of time from some page on; the decorations of a column are in the
two rows at which its vertex changes.  A cyclic permutation of the rows moves the first page, and
two rows whose chords are present on one page do not interleave.

## Main definitions

* `LowDimensionalTopology.Movie.IsGridOf`, with the data `LowDimensionalTopology.Movie.GridChart`.

## Main results

* `LowDimensionalTopology.Movie.GridChart.exists_rotate`
* `LowDimensionalTopology.Movie.GridChart.onOneArc`
-/

open Finset Function Grid Grid.Diagram

namespace LowDimensionalTopology.Movie

variable {M T n : ℕ}

/-- How the columns and rows of a grid diagram are vertices and pages of a movie. -/
structure GridChart (G : Diagram n) (m : Movie M T) [NeZero T] where
  /-- The vertex of a column. -/
  col : Fin n → Fin M
  /-- The page after which the event of a row happens. -/
  row : Fin n → ZMod T
  /-- The page from which on the rows are numbered. -/
  start : ZMod T
  strictMono_col : StrictMono col
  exists_col : ∀ p, (∃ i, col i = p) ↔ p ∈ m.linkPts
  strictMono_row : StrictMono fun r => (row r - start).val
  exists_row : ∀ t, (∃ r, row r = t) ↔ m.IsBirthAt t ∨ m.IsDeathAt t
  col_mem_O : ∀ i, col i ∈ m.changedAt (row (G.O i))
  col_mem_X : ∀ i, col i ∈ m.changedAt (row (G.X i))

variable [NeZero T]

/-- The diagram is a grid of the movie: columns are the vertices of the link in order, rows are the
births and deaths in time order from some page on, and each vertex changes at the two rows of its
column. -/
def IsGridOf (G : Diagram n) (m : Movie M T) : Prop := Nonempty (GridChart G m)

/-- The place of a difference of two pages. -/
theorem val_sub_eq_ite (a b : ZMod T) :
    (a - b).val = if b.val ≤ a.val then a.val - b.val else a.val + T - b.val := by
  split_ifs with h
  · exact ZMod.val_sub h
  · have h₁ := ZMod.val_lt b
    by_cases h₂ : T ≤ (a - b).val + b.val
    · have := ZMod.val_add_val_of_le h₂
      rw [sub_add_cancel] at this
      omega
    · have := ZMod.val_add_of_lt (a := a - b) (b := b) (by omega)
      rw [sub_add_cancel] at this
      omega

/-- The places with a property that goes down are those below their number. -/
theorem lt_card_filter_iff {P : Fin n → Prop} [DecidablePred P] (h : ∀ a b, a ≤ b → P b → P a)
    (r : Fin n) : (r : ℕ) < (univ.filter P).card ↔ P r := by
  refine ⟨fun hr => ?_, fun hP => ?_⟩
  · by_contra hP
    have := card_le_card (s := univ.filter P) (t := Finset.Iio r) fun q hq =>
      mem_Iio.2 (not_le.1 fun hle => hP (h r q hle (mem_filter.1 hq).2))
    rw [Fin.card_Iio] at this
    omega
  · have := card_le_card (s := Finset.Iic r) (t := univ.filter P) fun q hq =>
      mem_filter.2 ⟨mem_univ _, h q r (mem_Iic.1 hq) hP⟩
    rw [Fin.card_Iic] at this
    omega

namespace GridChart

variable {G : Diagram n} {m : Movie M T} (c : GridChart G m)

/-- Different rows are different events. -/
theorem row_injective : Injective c.row := fun r s h =>
  c.strictMono_row.injective (by simp only [h])

/-- The two ends of the chord born or dead at a row are the vertices of its two decorations. -/
theorem changedAt_row (r : Fin n) :
    m.changedAt (c.row r) = {c.col (G.O.symm r), c.col (G.X.symm r)} := by
  have hne : c.col (G.O.symm r) ≠ c.col (G.X.symm r) := fun h => G.O_ne_X (G.O.symm r) (by
    conv_rhs => rw [c.strictMono_col.injective h, Equiv.apply_symm_apply]
    rw [Equiv.apply_symm_apply])
  refine (eq_of_subset_of_card_le ?_ ?_).symm
  · refine insert_subset ?_ (singleton_subset_iff.2 ?_)
    · simpa using c.col_mem_O (G.O.symm r)
    · simpa using c.col_mem_X (G.X.symm r)
  · rw [card_pair hne]
    rcases (c.exists_row _).1 ⟨r, rfl⟩ with h | h <;> exact h.1.le

/-- The two decorations of a row are at different vertices. -/
theorem col_ne (r : Fin n) : c.col (G.O.symm r) ≠ c.col (G.X.symm r) := fun h => by
  have h₂ : (m.changedAt (c.row r)).card = 2 := by
    rcases (c.exists_row _).1 ⟨r, rfl⟩ with h | h <;> exact h.1
  rw [c.changedAt_row, h] at h₂
  simp at h₂

include c in
/-- A grid diagram of a movie has as many columns as the link has vertices. -/
theorem card_linkPts : m.linkPts.card = n := by
  have : m.linkPts = univ.image c.col := by
    ext p
    rw [← c.exists_col]
    simp
  rw [this, card_image_of_injective _ c.strictMono_col.injective, card_univ, Fintype.card_fin]

/-- **The rows may be numbered from any page on**, after one cyclic permutation. -/
theorem exists_rotate [NeZero n] (s : ZMod T) :
    ∃ G' : Diagram n, G.IsCyclicPermutation G' ∧
      ∃ c' : GridChart G' m, c'.start = s ∧ c'.col = c.col := by
  set d := (s - c.start).val with hd
  set o : Fin n → ℕ := fun r => (c.row r - c.start).val with ho
  have hlt : ∀ r, o r < T := fun r => ZMod.val_lt _
  set k := ((univ : Finset (Fin n)).filter fun r => o r < d).card with hk
  have hiff : ∀ r : Fin n, o r < d ↔ (r : ℕ) < k := fun r => (lt_card_filter_iff
    (fun a b hab hb => lt_of_le_of_lt (c.strictMono_row.monotone hab) hb) r).symm
  have hsub : ∀ r, (c.row r - s).val = if d ≤ o r then o r - d else o r + T - d := fun r => by
    rw [show c.row r - s = c.row r - c.start - (s - c.start) by ring, val_sub_eq_ite]
  set a : Fin n := ⟨k % n, Nat.mod_lt _ (NeZero.pos n)⟩
  have hG : ∀ σ : Equiv.Perm (Fin n), finCycle (-a) * σ * finCycle 0 = finCycle (-a) * σ :=
    fun σ => Equiv.ext fun i => by simp
  let G' : Diagram n := GridMoves.relabelRows G (finCycle (-a))
  refine ⟨G', ⟨-a, 0, (hG _).symm, (hG _).symm⟩,
    ⟨c.col, fun r => c.row (r + a), s, c.strictMono_col, c.exists_col, ?_, fun t => ?_,
      fun i => ?_, fun i => ?_⟩, rfl, rfl⟩
  · intro r r' hr
    have h1 := hiff (r + a)
    have h2 := hiff (r' + a)
    have hT := hlt (r + a)
    have hT' := hlt (r' + a)
    have hk' : k ≤ n := (card_le_univ _).trans_eq (Fintype.card_fin n)
    have hval : ∀ q : Fin n, ((q + a : Fin n) : ℕ) =
        if (q : ℕ) + k < n then q + k else q + k - n := fun q => by
      rw [Fin.val_add]
      rcases hk'.eq_or_lt with e | e
      · simp [a, e, Nat.mod_eq_of_lt q.isLt]
      · rw [show (a : ℕ) = k from Nat.mod_eq_of_lt e]
        split_ifs with hq
        · exact Nat.mod_eq_of_lt hq
        · rw [Nat.mod_eq_sub_mod (not_lt.1 hq), Nat.mod_eq_of_lt]
          omega
    have hv := hval r
    have hv' := hval r'
    have hord : (r + a : Fin n) < r' + a → o (r + a) < o (r' + a) := fun h => c.strictMono_row h
    change (c.row (r + a) - s).val < (c.row (r' + a) - s).val
    rw [hsub, hsub]
    rw [Fin.lt_def] at hr hord
    have hd' : d < T := ZMod.val_lt _
    split_ifs at hv hv' ⊢ <;> omega
  · rw [← c.exists_row]
    exact ⟨fun ⟨r, h⟩ => ⟨_, h⟩, fun ⟨r, h⟩ => ⟨r - a, by simpa using h⟩⟩
  · simpa [G', GridMoves.relabelRows] using c.col_mem_O i
  · simpa [G', GridMoves.relabelRows] using c.col_mem_X i

end GridChart

/-- A chord that separates no other: the four ends do not interleave. -/
theorem onOneArc_of_isNoncrossing {f : Fin M → Fin M} (hf : Involutive f) (hnc : IsNoncrossing f)
    {φ : Fin n → Fin M} (hφ : StrictMono φ) {a b x y : Fin n} (hab : f (φ a) = φ b)
    (hxy : f (φ x) = φ y) (h₀ : a ≠ b) (h₁ : x ≠ y) (h₂ : x ≠ a) (h₃ : x ≠ b) :
    OnOneArc a b x y := by
  have hya : y ≠ a := fun e => h₃ (hφ.injective (hf.injective (by
    rw [hxy, e, ← hab, hf])))
  have hyb : y ≠ b := fun e => h₂ (hφ.injective (hf.injective (by rw [hxy, e, hab])))
  have hba : f (φ b) = φ a := by rw [← hab, hf]
  have hyx : f (φ y) = φ x := by rw [← hxy, hf]
  have k : ∀ {u v q r : Fin n}, f (φ u) = φ v → f (φ q) = φ r → u < q → q < v → u < r ∧ r < v :=
    fun hu hq l₁ l₂ => by
      have := hnc _ _ (hφ l₁) (hu ▸ hφ l₂)
      rwa [hu, hq, hφ.lt_iff_lt, hφ.lt_iff_lt] at this
  have k1 := k hab hxy
  have k2 := k hab hyx
  have k3 := k hba hxy
  have k4 := k hba hyx
  simp only [Fin.lt_def] at k1 k2 k3 k4
  simp only [OnOneArc, InOpenArc, Fin.lt_def]
  rw [Ne, Fin.ext_iff] at h₀ h₁ h₂ h₃ hya hyb
  omega

/-- The chords of two rows present on one page do not interleave. -/
theorem GridChart.onOneArc {G : Diagram n} {m : Movie M T} (c : GridChart G m) {u : ZMod T}
    {r s : Fin n} (hr : m.mate u (c.col (G.O.symm r)) = c.col (G.X.symm r))
    (hs : m.mate u (c.col (G.O.symm s)) = c.col (G.X.symm s)) (hrs : r ≠ s)
    (h : G.O.symm s ≠ G.X.symm r) :
    OnOneArc (G.O.symm r) (G.X.symm r) (G.O.symm s) (G.X.symm s) :=
  onOneArc_of_isNoncrossing (m.involutive u) (m.noncrossing u) c.strictMono_col hr hs
    (fun e => c.col_ne r (congrArg c.col e)) (fun e => c.col_ne s (congrArg c.col e))
    (fun e => hrs (G.O.symm.injective e.symm)) h

end LowDimensionalTopology.Movie
