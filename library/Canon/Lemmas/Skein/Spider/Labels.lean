/-
The vertices of planar webs are vertices with labels.
-/
import Canon.Skein.Spider.PlanarWeb
import Mathlib.Data.Nat.ModEq

/-!
# Vertices with labels

Kuperberg's local models are a set of colours with an involution and, for every word `u` of colours,
an arbitrary set `L u` of labels: a vertex has one edge distinguished as first, and if its edges
read `u` from there on, then it is labelled by an element of `L u`. Read from all its edges, these
are the vertices of a `Skein.PlanarWebSignature`, and every signature arises so from sets `L u`,
apart from its vertices without a first edge.

## Main definitions

* `Skein.PlanarWebSignature.ofLabels`: the signature of sets of labels.

## Main results

* `Skein.PlanarWebSignature.exists_ofLabels`: the marked vertices of a signature.
-/

open Function

namespace Skein.PlanarWebSignature

section

variable {X : Type} {L : List X → Type}

/-- The next edge of a labelled vertex, which may have no edges. -/
def nextEdge (v : Σ u : List X, L u × Fin (u.length - 1 + 1)) :
    Σ u : List X, L u × Fin (u.length - 1 + 1) :=
  ⟨v.1, v.2.1, v.2.2 + 1⟩

/-- The edge after `k` steps. -/
theorem nextEdge_iterate (v : Σ u : List X, L u × Fin (u.length - 1 + 1)) (k : ℕ) :
    nextEdge^[k] v =
      ⟨v.1, v.2.1, (v.2.2 + k) % (v.1.length - 1 + 1), Nat.mod_lt _ (Nat.succ_pos _)⟩ := by
  induction k with
  | zero => simp [Nat.mod_eq_of_lt v.2.2.isLt]
  | succ k ih =>
    rw [iterate_succ_apply', ih, nextEdge]
    simp [Fin.ext_iff, Fin.val_add, add_assoc]

/-- A vertex with edges is read in as many ways as it has edges. -/
theorem minimalPeriod_nextEdge (v : Σ u : List X, L u × Fin (u.length - 1 + 1)) :
    minimalPeriod nextEdge v = v.1.length - 1 + 1 := by
  have h (k : ℕ) : IsPeriodicPt nextEdge k v ↔ v.1.length - 1 + 1 ∣ k := by
    obtain ⟨u, l, i⟩ := v
    rw [IsPeriodicPt, IsFixedPt, nextEdge_iterate]
    simp only [Sigma.mk.injEq, heq_eq_eq, Prod.mk.injEq, true_and, Fin.ext_iff]
    have hi : (i : ℕ) % (u.length - 1 + 1) = i := Nat.mod_eq_of_lt i.isLt
    rw [← Nat.modEq_zero_iff_dvd]
    exact ⟨fun h => Nat.ModEq.add_left_cancel' i (h.trans hi.symm),
      fun h => by simpa [Nat.ModEq, hi] using Nat.ModEq.add_left (i : ℕ) h⟩
  exact Nat.dvd_antisymm (IsPeriodicPt.minimalPeriod_dvd ((h _).2 dvd_rfl))
    ((h _).1 (isPeriodicPt_minimalPeriod _ _))

end

/-- **The labelled vertices of Kuperberg.** A vertex is a word `u`, a label in `L u` and the number
of the edge from which it is read; a vertex without edges is read in one way.

See more: kuperberg-spiders p.10 -/
def ofLabels {X : Type} (dual : X → X) (dual_dual : ∀ c, dual (dual c) = c) (L : List X → Type) :
    PlanarWebSignature where
  Colour := X
  Vertex := Σ u : List X, L u × Fin (u.length - 1 + 1)
  dual := dual
  dual_dual := dual_dual
  legs v := v.1.rotate v.2.2
  turn := nextEdge
  legs_turn := by
    rintro ⟨u, l, i⟩
    rcases eq_or_ne u [] with rfl | h
    · simp [nextEdge]
    · have hu : u.length - 1 + 1 = u.length := Nat.sub_add_cancel (List.length_pos_iff.2 h)
      rw [List.rotate_rotate, ← List.rotate_mod u (i + 1)]
      refine congrArg u.rotate ?_
      rw [nextEdge, Fin.val_add]
      simp [hu]
  turn_orbit := by
    rintro ⟨u, l, i⟩
    rcases eq_or_ne u [] with rfl | h
    · exact .inl (congrArg _ (congrArg _ (Subsingleton.elim (α := Fin 1) _ _)))
    · refine .inr ⟨by simpa using h, ?_⟩
      rw [minimalPeriod_nextEdge, List.length_rotate]
      exact Nat.sub_add_cancel (List.length_pos_iff.2 h)

/-- A vertex has as many turns as edges, or is its own turn. -/
theorem mem_periodicPts (S : PlanarWebSignature) (v : S.Vertex) : v ∈ periodicPts S.turn := by
  obtain h | ⟨h, h'⟩ := S.turn_orbit v
  · exact mk_mem_periodicPts one_pos h
  · exact minimalPeriod_pos_iff_mem_periodicPts.1 (h' ▸ List.length_pos_iff.2 h)

/-- **Every signature consists of Kuperberg's labelled vertices**, apart from its vertices with
several edges none of which is the first. -/
theorem exists_ofLabels (S : PlanarWebSignature) : ∃ (L : List S.Colour → Type)
    (f : (ofLabels S.dual S.dual_dual L).Vertex → S.Vertex), Injective f ∧
      (∀ v, S.legs (f v) = (ofLabels S.dual S.dual_dual L).legs v) ∧
      (∀ v, f ((ofLabels S.dual S.dual_dual L).turn v) = S.turn (f v)) ∧
      ∀ v, v ∈ Set.range f ↔ ¬ (S.turn v = v ∧ 1 < (S.legs v).length) := by
  have legs_iterate (v : S.Vertex) (n : ℕ) : S.legs (S.turn^[n] v) = (S.legs v).rotate n := by
    induction n with
    | zero => simp
    | succ n ih => rw [iterate_succ_apply', S.legs_turn, ih, List.rotate_rotate]
  let first (v : S.Vertex) : S.Vertex := (Quotient.mk (Setoid.ker (periodicOrbit S.turn)) v).out
  have first_iterate (v : S.Vertex) (n : ℕ) : first (S.turn^[n] v) = first v :=
    congrArg Quotient.out (Quotient.sound (periodicOrbit_apply_iterate_eq (S.mem_periodicPts v) n))
  have exists_iterate (v : S.Vertex) : ∃ n, S.turn^[n] (first v) = v := by
    have h : periodicOrbit S.turn (first v) = periodicOrbit S.turn v :=
      Quotient.mk_out (s := Setoid.ker (periodicOrbit S.turn)) v
    rw [← mem_periodicOrbit_iff (S.mem_periodicPts _), h]
    exact self_mem_periodicOrbit (S.mem_periodicPts v)
  let plain (v : S.Vertex) : Prop := S.turn v = v ∧ 1 < (S.legs v).length
  have plain_iterate (v : S.Vertex) (n : ℕ) : plain (S.turn^[n] v) ↔ plain v := by
    refine and_congr ?_ (by rw [legs_iterate, List.length_rotate])
    rw [← IsFixedPt, ← minimalPeriod_eq_one_iff_isFixedPt, ← IsFixedPt,
      ← minimalPeriod_eq_one_iff_isFixedPt, minimalPeriod_apply_iterate (S.mem_periodicPts v)]
  have period (v : S.Vertex) (h : ¬ plain v) :
      minimalPeriod S.turn v = (S.legs v).length - 1 + 1 := by
    obtain h' | ⟨h', h''⟩ := S.turn_orbit v
    · rw [minimalPeriod_eq_one_iff_isFixedPt.2 h']
      have : ¬ 1 < (S.legs v).length := fun h1 => h ⟨h', h1⟩
      omega
    · rw [h'']
      exact (Nat.sub_add_cancel (List.length_pos_iff.2 h')).symm
  refine ⟨fun u => {v // first v = v ∧ S.legs v = u ∧ ¬ plain v},
    fun x => S.turn^[x.2.2] x.2.1.1, ?_, ?_, ?_, fun v => ⟨?_, fun hv => ?_⟩⟩
  · rintro ⟨_, ⟨v, hv, rfl, hp⟩, i⟩ ⟨_, ⟨w, hw, rfl, hq⟩, j⟩ h
    change S.turn^[i] v = S.turn^[j] w at h
    obtain rfl : v = w := by rw [← hv, ← first_iterate v i, h, first_iterate, hw]
    have hij := (iterate_eq_iterate_iff_of_lt_minimalPeriod (by rw [period v hp]; exact i.isLt)
      (by rw [period v hp]; exact j.isLt)).1 h
    rw [Fin.ext hij]
  · rintro ⟨_, ⟨v, hv, rfl, hp⟩, i⟩
    exact legs_iterate v i
  · rintro ⟨_, ⟨v, hv, rfl, hp⟩, i⟩
    have h (n : ℕ) : S.turn^[(n + 1) % ((S.legs v).length - 1 + 1)] v = S.turn (S.turn^[n] v) := by
      rw [← iterate_succ_apply' S.turn, ← period v hp, iterate_mod_minimalPeriod_eq]
    refine Eq.trans (congrArg (S.turn^[·] v) ?_) (h i)
    exact (Fin.val_add i 1).trans (by simp)
  · rintro ⟨⟨_, ⟨w, hw, rfl, hp⟩, i⟩, rfl⟩
    exact fun h => hp ((plain_iterate w i).1 h)
  · obtain ⟨n, hn⟩ := exists_iterate v
    have hp : ¬ plain (first v) := fun h => hv (by rw [← hn]; exact (plain_iterate _ n).2 h)
    refine ⟨⟨_, ⟨first v, ?_, rfl, hp⟩, ⟨n % _, Nat.mod_lt _ (Nat.succ_pos _)⟩⟩, ?_⟩
    · rw [← first_iterate (first v) n, hn]
    · change S.turn^[n % _] (first v) = v
      rw [← period _ hp, iterate_mod_minimalPeriod_eq, hn]

end Skein.PlanarWebSignature
