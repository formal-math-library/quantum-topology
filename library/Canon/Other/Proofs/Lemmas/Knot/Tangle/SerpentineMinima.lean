import Canon.Other.Proofs.Lemmas.Knot.Tangle.SerpentinePlat

/-!
# The minima and the braid of a serpentine bottom tangle

The minima of a serpentine are opened upwards at odd places, and the colours of a trace of them
join the pairs of each block and lead from its last pair to the bottom. The braid word of a
serpentine can be read on as many strands written in another way.

## Main statements

* `Canon.SlicedTangle.forall_serpentineCups`: the shape of the minima.
* `Canon.SlicedTangle.traces_serpentineCups`: the traces of the minima.
* `Canon.SlicedTangle.braidSlices_cast`: the slices of a word with renamed strands.
-/

namespace Canon

namespace SlicedTangle

open BottomTangleDiagram (blockIndex finSigmaFinEquiv_succ)

theorem forall_blockCups {κ : Type*} (a : κ) : ∀ (j : ℕ), ∀ y ∈ blockCups a j,
    ∃ l b r, y = ⟨l, .cup b, r⟩ ∧ b.2 = true ∧ Odd l.length
  | 0, y, hy => by simp [blockCups] at hy
  | j + 1, y, hy => by
    rcases List.mem_append.1 hy with hy | hy
    · exact forall_blockCups a j y hy
    · obtain rfl := List.mem_singleton.1 hy
      exact ⟨_, _, _, rfl, rfl, odd_one⟩

/-- The minima of a serpentine are opened upwards behind an odd number of ends. -/
theorem forall_serpentineCups {κ : Type*} : ∀ {n : ℕ} (c : Fin n → κ) (l : Fin n → ℕ),
    ∀ y ∈ serpentineCups c l, ∃ u b r, y = ⟨u, .cup b, r⟩ ∧ b.2 = true ∧ Odd u.length
  | 0, _, _, y, hy => by simp [serpentineCups] at hy
  | n + 1, c, l, y, hy => by
    rcases List.mem_append.1 hy with hy | hy <;> obtain ⟨z, hz, rfl⟩ := List.mem_map.1 hy
    · obtain ⟨u, b, r, rfl, hb, hu⟩ := forall_blockCups _ _ z hz
      exact ⟨_, b, _, rfl, hb, by simpa using hu⟩
    · obtain ⟨u, b, r, rfl, hb, hu⟩ := forall_serpentineCups _ _ z hz
      refine ⟨_, b, _, rfl, hb, ?_⟩
      rw [List.length_append, length_blockEnds]
      exact (even_two_mul _).add_odd hu

/-- The minima of a serpentine join the pairs of a block and lead from the last one to the
bottom. -/
theorem traces_serpentineCups {α : Type*} : ∀ {n : ℕ} (l : Fin n → ℕ) {S T C : List α},
    Traces (serpentineCups (fun _ : Fin n => ()) l) S T C → S.length = 2 * n →
    T.length = 2 * ∑ i, (l i + 1) ∧ ∀ (i : Fin n) (j : Fin (l i + 1)),
      T[2 * (finSigmaFinEquiv (n := fun i => l i + 1) ⟨i, j⟩ : ℕ) + 1]? =
        if (j : ℕ) < l i then T[2 * (finSigmaFinEquiv (n := fun i => l i + 1) ⟨i, j⟩ : ℕ) + 2]?
        else S[2 * (i : ℕ) + 1]?
  | 0, l, S, T, C, h, hS => by
    obtain rfl := List.length_eq_zero_iff.1 hS
    exact ⟨by simp [← h.1], fun i => i.elim0⟩
  | n + 1, l, S, T, C, h, hS => by
    obtain ⟨x, y, S, rfl⟩ : ∃ x y S', S = x :: y :: S' := by
      match S, hS with
      | x :: y :: S', _ => exact ⟨x, y, S', rfl⟩
    have hS' : S.length = 2 * n := by simp at hS; omega
    obtain ⟨U, C₁, C₂, h₁, h₂, rfl⟩ := Traces.exists_of_append h
    obtain ⟨A, hA, rfl⟩ := Traces.exists_of_whisker (L := []) (M := [x, y]) (R := S)
      h₁ rfl rfl (by rw [pairEnds_unit, hS']; simp [List.length_flatten, mul_comm])
    obtain ⟨hlen, -, hy, hmid, -⟩ := traces_blockCups () hA
    obtain ⟨B, hB, rfl⟩ := Traces.exists_of_whisker (L := A) (M := S) (R := [])
      h₂ (by simp) (by rw [hlen, length_blockEnds]) rfl
    obtain ⟨hlenB, hB⟩ := traces_serpentineCups (fun i => l i.succ) hB hS'
    obtain ⟨e₀, e₁⟩ := finSigmaFinEquiv_succ l
    refine ⟨by simp [hlen, hlenB, Fin.sum_univ_succ]; omega, Fin.cases (fun j => ?_) fun i j => ?_⟩
    · rw [e₀, List.getElem?_append_left (by omega)]
      split_ifs with hj
      · rw [List.getElem?_append_left (by omega)]
        exact hmid j hj
      · rw [show (j : ℕ) = l 0 by omega, hy]
        simp
    · simp only [List.append_nil]
      rw [e₁, List.getElem?_append_right (by omega), List.getElem?_append_right (by omega)]
      have h' := hB i j
      rw [show 2 * (l 0 + 1 + (finSigmaFinEquiv (n := fun i => l (Fin.succ i) + 1) ⟨i, j⟩ : ℕ)) +
          1 - A.length = 2 * (finSigmaFinEquiv (n := fun i => l (Fin.succ i) + 1) ⟨i, j⟩ : ℕ) + 1
          by omega,
        show 2 * (l 0 + 1 + (finSigmaFinEquiv (n := fun i => l (Fin.succ i) + 1) ⟨i, j⟩ : ℕ)) +
          2 - A.length = 2 * (finSigmaFinEquiv (n := fun i => l (Fin.succ i) + 1) ⟨i, j⟩ : ℕ) + 2
          by omega, h']
      simp [show 2 * ((i : ℕ) + 1) + 1 = (2 * (i : ℕ) + 1) + 1 + 1 by omega]

theorem braidSlices_cast {κ : Type*} {m m' : ℕ} (e : m - 1 = m' - 1) (s : List (TangleEnd κ)) :
    ∀ w : BraidWord m,
      braidEnds s (n := m') (w.map (Prod.map (Fin.cast e) _root_.id)) = braidEnds s w ∧
      braidSlices (Coupon := NoCoupon κ) s (n := m') (w.map (Prod.map (Fin.cast e) _root_.id)) =
        braidSlices s w
  | [] => ⟨rfl, rfl⟩
  | c :: w => by
    obtain ⟨h₁, h₂⟩ := braidSlices_cast e s w
    exact ⟨by simp [braidEnds, h₁], by simp [braidSlices, h₁, h₂]⟩

end SlicedTangle

theorem BraidGroup.toPerm_ofWord_cast {m m' : ℕ} (e : m = m') (w : BraidWord m) :
    BraidGroup.ofWord w ∈ BraidGroup.pureBraidGroup m →
      BraidGroup.toPerm (BraidGroup.ofWord (n := m')
        (w.map (Prod.map (Fin.cast (congrArg (· - 1) e)) _root_.id))) = 1 := by
  subst e
  intro hw
  simpa using MonoidHom.mem_ker.1 hw

end Canon
