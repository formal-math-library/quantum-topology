/-
Tracking the curves of two normal systems of a pants pattern which differ by the twist around
the push-off of a curve.
-/
import Canon.Lemmas.Surface.VertexSlide.TwistTrack

/-!
# Tracking the twist around the push-off of a curve of a pants pattern

Let `lam` be an ideal triangulation with the sides of a pants pattern `Q`, and let `γ` and `γ'`
be cut normal curve systems of `lam` such that `γ` has no arc around the corner `1` of the hole
triangle of the port `j` of the pair of pants `p`, and `γ'` has on every edge as many points as
`γ` and, for every point of `γ` on the loop of that hole triangle, as many as the push-off of
the curve into `p`.  Then the curves of the two systems correspond one to one, and the curve of
`γ'` which belongs to a curve of `γ` has, run forwards or backwards, a cut structure with the
pieces of the first curve and, at every passage of the first curve across the loop, the four
pieces of one turn around the push-off.

## Main statements

* `Surface.IdealTriangulation.IsNormalSystem.exists_equiv_isCutStructure_of_pushOffNumbers`:
  the correspondence of the curves, with the cut structures of the twisted curves.
-/

open scoped Manifold ContDiff
open Set Sum

namespace Surface

open IdealRealization PantsPattern

namespace IdealTriangulation

variable {P Γ : Type*} {Q : PantsPattern P Γ} {S : Type*} [TopologicalSpace S]
  [ChartedSpace (EuclideanHalfSpace 2) S]
  {lam : IdealTriangulation S (P × (Bool ⊕ Fin 3)) (Γ ⊕ P × Fin 3 × Bool)} {n n' : ℕ}
  {γ : Fin n → ℝ → S} {γ' : Fin n' → ℝ → S}
  {K : Fin n → ℕ} {T : Fin n → ℤ → ℝ} {G : Fin n → ℤ → P × (Bool ⊕ Fin 3)}
  {A B : Fin n → ℤ → Fin 3} {Y : Fin n → ℤ → ℝ → Fin 3 → ℝ}
  {K' : Fin n' → ℕ} {T' : Fin n' → ℤ → ℝ} {G' : Fin n' → ℤ → P × (Bool ⊕ Fin 3)}
  {A' B' : Fin n' → ℤ → Fin 3} {Y' : Fin n' → ℤ → ℝ → Fin 3 → ℝ}

/-- **Tracking the twist around a push-off.**  Let `γ` and `γ'` be cut normal curve systems of
an ideal triangulation with the sides of a pants pattern `Q`, such that `γ` has corner numbers
`x` with no arc around the corner `1` of the hole triangle of the port `j` of the pair of pants
`p`, and `γ'` has on every edge as many points as `γ` plus, for every point of `γ` on the loop
of that hole triangle, the number of points of the push-off of the curve into `p`.  Then the
curves of the two systems correspond one to one, and the curve of `γ'` which belongs to `γ i`
has, run forwards or backwards, a cut structure of the following kind.  The piece `κ` of `γ i`
is its piece `J κ`: the same face, the same sides.  After a piece of `γ i` which enters the hole
triangle through the loop come the four pieces of one turn around the push-off, backwards;
before a piece of `γ i` which leaves the hole triangle through the loop come the four pieces of
one turn around the push-off, forwards; there are no other pieces. -/
theorem IsNormalSystem.exists_equiv_isCutStructure_of_pushOffNumbers
    (hside : lam.side = Q.side) (hn : lam.IsNormalSystem γ) (hn' : lam.IsNormalSystem γ')
    (hcs : ∀ i, lam.IsCutStructure (γ i) (K i) (T i) (G i) (A i) (B i) (Y i))
    (hcs' : ∀ i, lam.IsCutStructure (γ' i) (K' i) (T' i) (G' i) (A' i) (B' i) (Y' i))
    {x : P × (Bool ⊕ Fin 3) → Fin 3 → ℕ}
    (hx : ∀ g k, (lam.sideParams (⋃ i, range (γ i)) g k).ncard = x g k + x g (k + 1))
    (p : P) (j : Fin 3) (h0 : x (p, inr j) 1 = 0)
    (hx' : ∀ e, (((⋃ i, range (γ' i)) ∩ lam.edgeSet e).ncard : ℤ) =
      ((⋃ i, range (γ i)) ∩ lam.edgeSet e).ncard + x (p, inr j) 2 * pushOffNumbers p j e) :
    ∃ τ : Fin n ≃ Fin n', ∀ i, ∃ (ε : ℝ) (t' : ℤ → ℝ) (f' : ℤ → P × (Bool ⊕ Fin 3))
      (a' b' : ℤ → Fin 3) (y' : ℤ → ℝ → Fin 3 → ℝ) (J : ℤ → ℤ), (ε = 1 ∨ ε = -1) ∧
      (∀ κ, A i κ ≠ B i κ) ∧
      (∀ κ, G i κ = (p, inr j) → ¬ (A i κ = 1 ∧ B i κ = 0) ∧ ¬ (A i κ = 0 ∧ B i κ = 1)) ∧
      lam.IsCutStructure (fun s => γ' (τ i) (ε * s)) (K' (τ i)) t' f' a' b' y' ∧ StrictMono J ∧
      (∀ κ, J (κ + K i) = J κ + K' (τ i)) ∧
      (∀ κ, f' (J κ) = G i κ ∧ a' (J κ) = A i κ ∧ b' (J κ) = B i κ) ∧
      (∀ κ, ¬ (G i κ = (p, inr j) ∧ A i κ = 1) →
        ¬ (G i (κ + 1) = (p, inr j) ∧ B i (κ + 1) = 1) → J (κ + 1) = J κ + 1) ∧
      (∀ κ, G i κ = (p, inr j) → A i κ = 1 → J (κ + 1) = J κ + 5 ∧
        f' (J κ + 1) = (p, inl (!Q.colour p)) ∧ a' (J κ + 1) = -j + 2 ∧ b' (J κ + 1) = -j ∧
        f' (J κ + 2) = (p, inr (j - 1)) ∧ a' (J κ + 2) = 2 ∧ b' (J κ + 2) = 0 ∧
        f' (J κ + 3) = (p, inl (Q.colour p)) ∧ a' (J κ + 3) = j + 2 ∧ b' (J κ + 3) = j ∧
        f' (J κ + 4) = (p, inr j) ∧ a' (J κ + 4) = 0 ∧ b' (J κ + 4) = 2) ∧
      ∀ κ, G i (κ + 1) = (p, inr j) → B i (κ + 1) = 1 → J (κ + 1) = J κ + 5 ∧
        f' (J κ + 1) = (p, inr j) ∧ a' (J κ + 1) = 2 ∧ b' (J κ + 1) = 0 ∧
        f' (J κ + 2) = (p, inl (Q.colour p)) ∧ a' (J κ + 2) = j ∧ b' (J κ + 2) = j + 2 ∧
        f' (J κ + 3) = (p, inr (j - 1)) ∧ a' (J κ + 3) = 0 ∧ b' (J κ + 3) = 2 ∧
        f' (J κ + 4) = (p, inl (!Q.colour p)) ∧ a' (J κ + 4) = -j ∧ b' (J κ + 4) = -j + 2 := by
  have hb : ∀ f k, ¬ IsBoundarySide lam.side f k := by
    rw [hside]
    exact Q.not_isBoundarySide_side
  have hσ : cornerPerm lam.sideLeTwo hb =
      cornerPerm Q.sideLeTwo_side Q.not_isBoundarySide_side :=
    Equiv.ext fun c => by rw [cornerPerm_apply, cornerPerm_apply, hside]
  obtain ⟨τ, hτ⟩ := hn.exists_equiv_isCutStructure_of_twistNumbers hb hn' hcs hcs' hx
    (Q.isTwistRun_of_side_eq hside lam.sideLeTwo hb p j h0) (by norm_num)
    (Q.ncard_sideParams_eq_twistNumbers hside hb p j hx hx')
  refine ⟨τ, fun i => ?_⟩
  obtain ⟨ε, t', f', a', b', y', J, hε, hcut, hmono, hper, hJ, hJ1, hfwd, hbwd⟩ := hτ i
  have hc := hn.isCutCurveOf hcs i
  -- the pieces of the first curve
  have hv : ∀ κ, (lam.cutState (⋃ i, range (γ i)) (T i) (G i) (A i) (Y i) κ).2.2 <
      x (G i κ) (A i κ) + x (G i κ) (A i κ + 1) := fun κ => by
    have h1 := hc.cutState_lt κ
    rw [hx] at h1
    exact h1
  have hF : ∀ κ, ∃ r', IsForcedPair (fun k => x (G i κ) k + x (G i κ) (k + 1)) (A i κ)
      (lam.cutState (⋃ i, range (γ i)) (T i) (G i) (A i) (Y i) κ).2.2 (B i κ) r' := fun κ => by
    have h1 := hc.forced κ
    simp only [hx] at h1
    exact ⟨_, h1⟩
  -- the corners of the run
  have hq1 : (cornerPerm lam.sideLeTwo hb ^ 1) (Q.portCorner p j 1) = ((p, inr (j - 1)), 0) := by
    rw [hσ]
    exact Q.cornerPerm_pow_portCorner p j 1 1 2 rfl
  have hq2 : (cornerPerm lam.sideLeTwo hb ^ 2) (Q.portCorner p j 1) =
      ((p, inl (!Q.colour p)), -j) := by
    rw [hσ]
    exact Q.cornerPerm_pow_portCorner p j 2 1 3 rfl
  have hq0 : (cornerPerm lam.sideLeTwo hb ^ 0) (Q.portCorner p j 1) =
      ((p, inl (Q.colour p)), j) := rfl
  refine ⟨ε, t', f', a', b', y', J, hε, fun κ => ?_, fun κ hG => ?_, hcut, hmono, hper, hJ, hJ1,
    fun κ hG hA => ?_, fun κ hG hB => ?_⟩
  · obtain ⟨r', h1⟩ := hF κ
    rcases h1 with ⟨e, -, -⟩ | ⟨e, -, -⟩
    · rw [e]
      exact ne_add_one_fin_three _
    · rw [e]
      exact ne_add_two_fin_three _
  · obtain ⟨r', h1⟩ := hF κ
    have h2 := hv κ
    rw [hG] at h1 h2
    refine ⟨fun e => ?_, fun e => ?_⟩
    · obtain ⟨eA, eB⟩ := e
      rw [eA] at h1
      have h3 := h1.eq_add_one_of_zero h0
      rw [eB] at h3
      exact absurd h3 (by decide)
    · obtain ⟨eA, eB⟩ := e
      have h3 := ((h1.eq_iff_of_zero h0 h2).1 eB).1
      rw [eA] at h3
      exact absurd h3 (by decide)
  · obtain ⟨e1, e2, e3, e4, e5⟩ := hfwd κ hG hA
    have h20 := e2 0 (by norm_num)
    have h21 := e2 1 (by norm_num)
    have h22 := e2 2 (by norm_num)
    have i0 : J κ + 1 + ((0 : ℕ) : ℤ) = J κ + 1 := by
      push_cast
      ring
    have i1 : J κ + 1 + ((1 : ℕ) : ℤ) = J κ + 2 := by
      push_cast
      ring
    have i2 : J κ + 1 + ((2 : ℕ) : ℤ) = J κ + 3 := by
      push_cast
      ring
    have i3 : J κ + 1 + ((3 : ℕ) : ℤ) = J κ + 4 := by
      push_cast
      ring
    rw [i0, show 3 - 1 - 0 = 2 from rfl, hq2] at h20
    rw [i1, show 3 - 1 - 1 = 1 from rfl, hq1] at h21
    rw [i2, show 3 - 1 - 2 = 0 from rfl, hq0] at h22
    rw [i3] at e3 e4 e5
    refine ⟨?_, h20.1, h20.2.1, h20.2.2, h21.1, h21.2.1, h21.2.2, h22.1, h22.2.1, h22.2.2,
      e3, e4, e5⟩
    rw [e1]
    push_cast
    ring
  · obtain ⟨e1, e2, e3, e4, e5⟩ := hbwd κ hG hB
    have h50 := e5 0 (by norm_num)
    have h51 := e5 1 (by norm_num)
    have h52 := e5 2 (by norm_num)
    have i0 : J κ + 2 + ((0 : ℕ) : ℤ) = J κ + 2 := by
      push_cast
      ring
    have i1 : J κ + 2 + ((1 : ℕ) : ℤ) = J κ + 3 := by
      push_cast
      ring
    have i2 : J κ + 2 + ((2 : ℕ) : ℤ) = J κ + 4 := by
      push_cast
      ring
    rw [i0, hq0] at h50
    rw [i1, hq1] at h51
    rw [i2, hq2] at h52
    refine ⟨?_, e2, e3, e4, h50.1, h50.2.1, h50.2.2, h51.1, h51.2.1, h51.2.2, h52.1, h52.2.1,
      h52.2.2⟩
    rw [e1]
    push_cast
    ring

end IdealTriangulation

end Surface
