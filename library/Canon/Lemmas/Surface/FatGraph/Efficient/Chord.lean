/-
Ends of chords at the vertices of a fat graph.
-/
import Canon.Lemmas.Surface.FatGraph.Efficient.Data
import Canon.Lemmas.Surface.FatGraph.SuccessorOrder

/-!
# Chord ends

* `Surface.FatGraph.IsChordEnd`: the keys which name a chord end at a dart.
* `Surface.FatGraph.IsChordEnd.mate`, `Surface.FatGraph.mate_mate`: the other end is one, and
  passing to the other end is an involution.
* `Surface.FatGraph.IsNoncrossing`: a set of chord ends without crossings.
-/

noncomputable section

open Classical

namespace Surface

namespace FatGraph

variable {G : FatGraph} {a b : G.Dart} {e : G.Dart × ℕ}

/-- The key of a chord end lies strictly between zero and the bound of its dart. -/
def IsChordEnd (G : FatGraph) (e : G.Dart × ℕ) : Prop :=
  0 < e.2 ∧ e.2 < G.keyBound e.1

/-- No two of the chord ends belong to chords which cross: a chord starting inside the free arc
of another one ends in it. -/
def IsNoncrossing (G : FatGraph) (E : Set (G.Dart × ℕ)) : Prop :=
  ∀ (a : G.Dart) (r i s : ℕ), (a, r) ∈ E → ((G.σ ^ i) a, s) ∈ E → r ≤ G.valence a →
    s ≤ G.valence a → 0 < i → i < r → i + s ≤ r ∨ (a ∉ G.marked ∧ G.valence a ≤ i + s)

theorem IsNoncrossing.mono {E F : Set (G.Dart × ℕ)} (hF : G.IsNoncrossing F) (hEF : E ⊆ F) :
    G.IsNoncrossing E :=
  fun a r i s h h' => hF a r i s (hEF h) (hEF h')

/-! ### The valence -/

theorem σ_pow_valence (a : G.Dart) : (G.σ ^ G.valence a) a = a :=
  pow_steps (SameVertex.refl G a)

theorem σ_pow_add_valence (a : G.Dart) (i : ℕ) :
    (G.σ ^ (i + G.valence a)) a = (G.σ ^ i) a :=
  pow_add_steps_self a i

private theorem valence_le_of_sameVertex (h : G.SameVertex a b) : G.valence b ≤ G.valence a := by
  refine steps_le (valence_pos a) ?_
  conv_lhs => rw [← pow_steps h, ← Equiv.Perm.mul_apply, ← pow_add, Nat.add_comm,
    σ_pow_add_valence, pow_steps h]

theorem valence_eq_of_sameVertex (h : G.SameVertex a b) : G.valence b = G.valence a :=
  le_antisymm (valence_le_of_sameVertex h) (valence_le_of_sameVertex h.symm)

@[simp] theorem valence_σ_pow (a : G.Dart) (i : ℕ) : G.valence ((G.σ ^ i) a) = G.valence a :=
  valence_eq_of_sameVertex (sameVertex_σ_pow a i)

theorem keyBound_eq_of_sameVertex (h : G.SameVertex a b) : G.keyBound b = G.keyBound a := by
  unfold keyBound
  rw [valence_eq_of_sameVertex h]
  simp only [h.mem_marked]

theorem keyBound_of_mem (h : a ∈ G.marked) : G.keyBound a = 2 * G.valence a + 1 :=
  if_pos h

theorem keyBound_of_notMem (h : a ∉ G.marked) : G.keyBound a = G.valence a :=
  if_neg h

/-! ### The other end -/

theorem sameVertex_mateDart (e : G.Dart × ℕ) : G.SameVertex e.1 (G.mateDart e) :=
  sameVertex_σ_pow _ _

theorem mateDart_of_le {r : ℕ} (h : r ≤ G.valence a) : G.mateDart (a, r) = (G.σ ^ r) a := by
  rw [mateDart, if_neg fun h' => absurd h (not_le.2 h'.2)]

theorem mateDart_of_lt {r : ℕ} (ha : a ∈ G.marked) (h : G.valence a < r) :
    G.mateDart (a, r) = (G.σ ^ (r - 1)) a := by
  rw [mateDart, if_pos ⟨ha, h⟩]

theorem mate_fst (e : G.Dart × ℕ) : (G.mate e).1 = G.mateDart e := rfl

theorem mate_snd (e : G.Dart × ℕ) : (G.mate e).2 = G.keyBound e.1 - e.2 := rfl

theorem keyBound_mate (e : G.Dart × ℕ) : G.keyBound (G.mate e).1 = G.keyBound e.1 :=
  keyBound_eq_of_sameVertex (sameVertex_mateDart e)

theorem IsChordEnd.le_valence_of_notMem {r : ℕ} (h : G.IsChordEnd (a, r)) (ha : a ∉ G.marked) :
    r ≤ G.valence a :=
  keyBound_of_notMem ha ▸ h.2.le

theorem IsChordEnd.mate (h : G.IsChordEnd e) : G.IsChordEnd (G.mate e) := by
  obtain ⟨h₁, h₂⟩ := h
  refine ⟨?_, ?_⟩
  · rw [mate_snd]
    omega
  · rw [keyBound_mate, mate_snd]
    omega

theorem mate_mate (h : G.IsChordEnd e) : G.mate (G.mate e) = e := by
  obtain ⟨a, r⟩ := e
  have hk := keyBound_mate (a, r)
  have hv : G.valence (G.mateDart (a, r)) = G.valence a :=
    valence_eq_of_sameVertex (sameVertex_mateDart (a, r))
  have hr₀ := h.1
  have hr₁ := h.2
  simp only at hr₀ hr₁
  refine Prod.ext ?_ (by rw [mate_snd, hk, mate_snd]; simp only; omega)
  show G.mateDart (G.mateDart (a, r), G.keyBound a - r) = a
  by_cases ha : a ∈ G.marked
  · have hb : G.mateDart (a, r) ∈ G.marked := (sameVertex_mateDart (a, r)).mem_marked.1 ha
    have hM := keyBound_of_mem ha
    by_cases hr : r ≤ G.valence a
    · rw [mateDart_of_lt hb (by omega), mateDart_of_le hr, ← Equiv.Perm.mul_apply, ← pow_add,
        show G.keyBound a - r - 1 + r = G.valence a + G.valence a by omega, σ_pow_add_valence,
        σ_pow_valence]
    · rw [mateDart_of_le (by omega), mateDart_of_lt ha (not_le.1 hr), ← Equiv.Perm.mul_apply,
        ← pow_add, show G.keyBound a - r + (r - 1) = G.valence a + G.valence a by omega,
        σ_pow_add_valence, σ_pow_valence]
  · have hM := keyBound_of_notMem ha
    rw [mateDart_of_le (by omega), mateDart_of_le (by omega), ← Equiv.Perm.mul_apply, ← pow_add,
      show G.keyBound a - r + r = G.valence a by omega, σ_pow_valence]

/-- At a marked vertex one end of a chord has the free arc going forward and the other backward. -/
theorem IsChordEnd.mate_snd_le_iff (h : G.IsChordEnd e) (he : e.1 ∈ G.marked) :
    (G.mate e).2 ≤ G.valence e.1 ↔ G.valence e.1 < e.2 := by
  have := keyBound_of_mem he
  have := h.2
  rw [mate_snd]
  omega

end FatGraph

end Surface

end
