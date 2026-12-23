/-
The balanced weights of a pants pattern modulo two, and the colouring of the faces by a vector
in the radical of the edge form modulo four.
-/
import Canon.Lemmas.Surface.CentralLattice
import Canon.Lemmas.Surface.IdealVertex
import Canon.Lemmas.Surface.PantsPattern.EdgeFormCone

/-!
# The triangular cone of a pants pattern modulo two

Let `Q` be a pants pattern.  Every balanced weight on the edges of its triangulation differs
from a vector of the triangular cone by a weight with even values.  So a weight `g` whose edge
form against every vector of the triangular cone is a multiple of `4` pairs in multiples of `4`
with all balanced weights, and the faces of the pattern have a colouring which accounts for the
parities of the corner numbers of `g`.

## Main results

* `Surface.PantsPattern.exists_mem_triangularConeVectors_forall_even_sub`: a balanced weight is
  a vector of the triangular cone up to even values.
* `Surface.PantsPattern.exists_colouring_of_forall_dvd_edgeForm`: the face colouring.
-/

open Sum

namespace Surface

namespace PantsPattern

open IdealRealization

variable {P Γ : Type*} (Q : PantsPattern P Γ)

/-- **The triangular cone modulo two.**  Every balanced weight on the edges of a pants pattern
differs from a vector of the triangular cone by a weight with even values. -/
theorem exists_mem_triangularConeVectors_forall_even_sub {l : Γ ⊕ P × Fin 3 × Bool → ℤ}
    (hl : l ∈ balancedExponents Q.side) :
    ∃ l' ∈ Q.triangularConeVectors, ∀ e, Even (l e - l' e) := by
  -- the balance of the two large triangles and of the three hole triangles
  have hlarge : ∀ p b, Even (l (inr (p, 0, b)) + l (inr (p, 1, b)) + l (inr (p, 2, b))) := by
    intro p b
    have h := hl (p, inl b)
    by_cases hb : b = Q.colour p
    · simpa [side, hb] using h
    · have h' : Even (l (inr (p, 2, b)) + l (inr (p, 1, b)) + l (inr (p, 0, b))) := by
        simpa [side, hb, Fin.rev] using h
      have e : l (inr (p, 0, b)) + l (inr (p, 1, b)) + l (inr (p, 2, b)) =
          l (inr (p, 2, b)) + l (inr (p, 1, b)) + l (inr (p, 0, b)) := by ring
      rw [e]
      exact h'
  have hhole : ∀ p j, Even (l (inr (p, j, Q.colour p)) + l (inl (Q.curve p j)) +
      l (inr (p, j, !Q.colour p))) := by
    intro p j
    have h := hl (p, inr j)
    simpa [side] using h
  -- the numbers on the curves and the free corner numbers, all equal to `2` or `3`
  set n : Γ → ℕ := fun c => 2 + (l (inl c) % 2).toNat with hn
  set τ : P → Fin 3 → ℕ := fun p j =>
    if j = 0 then 2 else if j = 1 then 2 + (l (inr (p, 0, Q.colour p)) % 2).toNat
    else 2 + ((l (inr (p, 0, Q.colour p)) + l (inr (p, 1, Q.colour p))) % 2).toNat with hτ
  have hn' : ∀ c, n c = 2 + (l (inl c) % 2).toNat := fun c => rfl
  have hτ0 : ∀ p, τ p 0 = 2 := fun p => rfl
  have hτ1 : ∀ p, τ p 1 = 2 + (l (inr (p, 0, Q.colour p)) % 2).toNat := fun p => rfl
  have hτ2 : ∀ p, τ p 2 =
      2 + ((l (inr (p, 0, Q.colour p)) + l (inr (p, 1, Q.colour p))) % 2).toNat := fun p => rfl
  have hnb : ∀ c, 2 ≤ n c ∧ n c ≤ 3 := fun c => by
    rw [hn' c]
    omega
  have hτb : ∀ p i, 2 ≤ τ p i := fun p i => by
    fin_cases i
    · exact (hτ0 p).ge
    · exact (hτ1 p).symm ▸ Nat.le_add_right _ _
    · exact (hτ2 p).symm ▸ Nat.le_add_right _ _
  have hpar : ∀ p, Even (n (Q.curve p 0) + n (Q.curve p 1) + n (Q.curve p 2)) := fun p => by
    have h0 := Int.even_iff.1 (hhole p 0)
    have h1 := Int.even_iff.1 (hhole p 1)
    have h2 := Int.even_iff.1 (hhole p 2)
    have h3 := Int.even_iff.1 (hlarge p (Q.colour p))
    have h4 := Int.even_iff.1 (hlarge p (!Q.colour p))
    rw [Nat.even_iff, hn', hn', hn']
    omega
  have hle : ∀ p i, n (Q.curve p (i + 1)) ≤ 2 * τ p i + n (Q.curve p i) + n (Q.curve p (i - 1)) :=
    fun p i => by
      have h1 := (hnb (Q.curve p (i + 1))).2
      have h2 := hτb p i
      omega
  refine ⟨Q.coneEdge n τ, ⟨Q.coneEdge_mem_coneVectors hpar hle, fun c => ?_, fun p j => ?_⟩,
    fun e => ?_⟩
  · rw [coneEdge_inl]
    have h1 := (hnb c).1
    omega
  · rw [coneEdge_inl, coneEdge_inl, coneEdge_inl]
    have h1 := (hnb (Q.curve p j)).2
    have h2 := (hnb (Q.curve p (j + 1))).1
    have h3 := (hnb (Q.curve p (j + 2))).1
    omega
  · rcases e with c | ⟨p, j, b⟩
    · rw [coneEdge_inl, Int.even_iff, hn' c]
      omega
    · rw [Int.even_iff]
      by_cases hb : b = Q.colour p
      · subst hb
        have d : Q.coneEdge n τ (inr (p, j, Q.colour p)) = τ p j + τ p (j + 1) := by
          simp [coneEdge]
        rw [d]
        have h3 := Int.even_iff.1 (hlarge p (Q.colour p))
        have t0 := hτ0 p
        have t1 := hτ1 p
        have t2 := hτ2 p
        fin_cases j
        · change (l (inr (p, 0, Q.colour p)) - ((τ p 0 : ℕ) + (τ p 1 : ℕ))) % 2 = 0
          omega
        · change (l (inr (p, 1, Q.colour p)) - ((τ p 1 : ℕ) + (τ p 2 : ℕ))) % 2 = 0
          omega
        · change (l (inr (p, 2, Q.colour p)) - ((τ p 2 : ℕ) + (τ p 0 : ℕ))) % 2 = 0
          omega
      · have hb' : b = !Q.colour p := by
          cases b <;> cases hq : Q.colour p <;> simp_all
        subst hb'
        have d : Q.coneEdge n τ (inr (p, j, !Q.colour p)) =
            n (Q.curve p j) + τ p j + τ p (j + 1) := by
          simp [coneEdge]
        rw [d]
        have hj := Int.even_iff.1 (hhole p j)
        have ej := hn' (Q.curve p j)
        -- the sum of two consecutive free corner numbers has the parity of the free arc
        have hτj : ((τ p j : ℤ) + (τ p (j + 1) : ℕ)) % 2 = l (inr (p, j, Q.colour p)) % 2 := by
          have h3 := Int.even_iff.1 (hlarge p (Q.colour p))
          have t0 := hτ0 p
          have t1 := hτ1 p
          have t2 := hτ2 p
          fin_cases j
          · change ((τ p 0 : ℤ) + (τ p 1 : ℕ)) % 2 = l (inr (p, 0, Q.colour p)) % 2
            omega
          · change ((τ p 1 : ℤ) + (τ p 2 : ℕ)) % 2 = l (inr (p, 1, Q.colour p)) % 2
            omega
          · change ((τ p 2 : ℤ) + (τ p 0 : ℕ)) % 2 = l (inr (p, 2, Q.colour p)) % 2
            omega
        omega

variable {g : Γ ⊕ P × Fin 3 × Bool → ℤ} {x : P × (Bool ⊕ Fin 3) → Fin 3 → ℕ}

/-- **The face colouring.**  Let `g` be a weight on the edges of a pants pattern with corner
numbers `x`, such that `4` divides the edge form of every vector of the triangular cone with
`g`.  Then the faces of the pattern have a colouring `c` with values in `ZMod 2` such that at
every pair of glued sides the colours of the two faces differ by the parity of the corner
numbers of `g` at the two glued corners. -/
theorem exists_colouring_of_forall_dvd_edgeForm [Fintype P] [Finite Γ]
    (hx : ∀ f j, g (Q.side f j) = x f j + x f (j + 1))
    (h : ∀ k' ∈ Q.triangularConeVectors, (4 : ℤ) ∣ edgeForm Q.side k' g) :
    ∃ c : P × (Bool ⊕ Fin 3) → ZMod 2, ∀ f j f' l, (f, j) ≠ (f', l) →
      Q.side f j = Q.side f' l → c f + x f j = c f' + x f' (l + 1) := by
  obtain ⟨c, t, hct⟩ := exists_colours_of_forall_four_dvd_edgeForm Q.sideLeTwo_side
    Q.not_isBoundarySide_side (y := fun f j => (x f j : ℤ)) hx (S := Q.triangularConeVectors)
    (fun l hl => by
      obtain ⟨l', hl', he⟩ := Q.exists_mem_triangularConeVectors_forall_even_sub hl
      exact ⟨l', AddSubgroup.subset_closure hl', he⟩) h
  refine ⟨c, fun f j f' l hne he => ?_⟩
  have hq : (Quot.mk (CornerGlued Q.side) (f, j) : Quot (CornerGlued Q.side)) =
      Quot.mk _ (f', l + 1) := Quot.sound (cornerGlued_of_side_eq Q.side he hne)
  have h1 := hct f j
  have h2 := hct f' (l + 1)
  rw [Int.cast_natCast] at h1 h2
  rw [h1, h2, hq]
  linear_combination CharTwo.add_self_eq_zero (c f) - CharTwo.add_self_eq_zero (c f')

end PantsPattern

end Surface
