/-
Coordinates are two-sided when the edge cocycles of order two are exact.
-/
import Canon.Lemmas.NormalSurface.Gluing.CellParity
import Canon.Lemmas.NormalSurfaces.Crushing.Basic
import Canon.Lemmas.NormalSurfaces.Decide.NonLinkSphere

/-!
# Two sides from exact cocycles

The parity of the points on the edges is an edge cocycle.  When it is exact, colours of the
vertices colour the two sides of every piece, so that a connected surface without octagon over
oriented tetrahedra has even Euler characteristic: there is no projective plane.

## Main results

* `NormalSurfaces.isCoorientable_of_exact`: exactness gives two sides.
* `NormalSurfaces.not_hasEulerCharacteristic_one_of_exact`: no Euler characteristic one.

This file contains lemmas and auxiliary definitions only.
-/

open TetrahedralGluing NormalSurface

namespace NormalSurfaces

variable {n : ℕ} {g : TetrahedralGluing (Fin n)} {x : Fin n × Fin 10 → ℕ}

/-- The parity of the points on an edge of a tetrahedron, read in the face `thirdCorner`. -/
def edgeParity (x : Fin n × Fin 10 → ℕ) (t : Fin n) (i j : Fin 4) : ZMod 2 :=
  if h : i = j then 0 else (edgeCount x ⟨(t, i, j), h⟩ : ZMod 2)

/-- The parity on an edge in any face at it. -/
theorem edgeParity_eq (x : Fin n × Fin 10 → ℕ) (t : Fin n) {a i j : Fin 4} (hi : a ≠ i)
    (hj : a ≠ j) : edgeParity x t i j =
      if i = j then 0 else (arcSum x (t, a) i + arcSum x (t, a) j : ℕ) := by
  unfold edgeParity
  split_ifs with h
  · rfl
  · rw [edgeCount_eq x ⟨(t, i, j), h⟩ (c := a) hi hj]

/-- The parities of a solution form an edge cocycle. -/
theorem isEdgeCocycle_edgeParity (hx : SolvesAll g.matchingEquations x) :
    IsEdgeCocycle g (edgeParity x) := by
  have hx' := (g.solvesAll_matchingEquations_iff x).1 hx
  refine ⟨fun t i j k => ?_, fun f i j hi hj => ?_⟩
  · obtain ⟨a, hai, haj, hak⟩ :=
      (by decide : ∀ i j k : Fin 4, ∃ a, a ≠ i ∧ a ≠ j ∧ a ≠ k) i j k
    rw [edgeParity_eq x t hai haj, edgeParity_eq x t haj hak, edgeParity_eq x t hai hak]
    push_cast
    rcases eq_or_ne i j with rfl | hij
    · simp
    rcases eq_or_ne j k with rfl | hjk
    · simp
    rcases eq_or_ne i k with rfl | hik
    · rw [if_neg hij, if_neg hjk, if_pos rfl]
      exact (by decide : ∀ p q r : ZMod 2, p + q + (q + p) = 0) _ _ 0
    · rw [if_neg hij, if_neg hjk, if_neg hik]
      exact (by decide : ∀ p q r : ZMod 2, p + q + (q + r) = p + r) _ _ _
  · obtain ⟨t, a⟩ := f
    have hne : ∀ b, b ≠ a → (g.partner (t, a)).2 ≠ g.vertexMap (t, a) b := fun b hb =>
      g.vertexMap_self (t, a) ▸ (g.vertexMap (t, a)).injective.ne hb.symm
    rw [edgeParity_eq x _ (hne i hi) (hne j hj), edgeParity_eq x t hi.symm hj.symm,
      hx' (t, a) i, hx' (t, a) j]
    by_cases h : i = j
    · simp [h]
    · rw [if_neg h, if_neg ((g.vertexMap (t, a)).injective.ne h)]

/-- Exactness of the parities colours the sides of all pieces without octagon. -/
theorem isCoorientable_of_exact (hc : IsCompatible x)
    (ho : octagonCount x = 0) (he : IsExactCocycle g (edgeParity x)) : g.IsCoorientable x := by
  classical
  obtain ⟨u, hu, hux⟩ := he
  -- the colour of the side of a piece, read at a corner at which it has an arc
  let col : Fin n × Fin 10 × ℕ → Fin 4 → ZMod 2 := fun p b =>
    u p.1 b + (pieceLayer x p.1 p.2.1 p.2.2 b : ZMod 2) + layerReversal p.2.1 b
  have hcol : ∀ (p : Fin n × Fin 10 × ℕ) (a c b e : Fin 4), p.2.2 < x (p.1, p.2.1) →
      arcNumber p.2.1 a b = 1 → arcNumber p.2.1 c e = 1 → col p b = col p e := by
    rintro ⟨t, k, j⟩ a c b e hj hab hce
    have hk7 : k.val < 7 := by
      by_contra h
      have h0 := apply_eq_zero_of_octagonCount ho t k (not_lt.1 h)
      simp only [h0] at hj
      exact Nat.not_lt_zero _ hj
    by_cases hbe : b = e
    · rw [hbe]
    have hk4 : 4 ≤ k.val := (by decide : ∀ (k : Fin 10) (a c b e : Fin 4), b ≠ e →
      arcNumber k a b = 1 → arcNumber k c e = 1 → 4 ≤ k.val) k a c b e hbe hab hce
    obtain ⟨d, hdb, hde⟩ := (by decide : ∀ b e : Fin 4, ∃ d, d ≠ b ∧ d ≠ e) b e
    have hpos : 0 < x (t, k) := Nat.lt_of_le_of_lt (Nat.zero_le _) hj
    have hedge := hux t b e
    rw [edgeParity_eq x t hdb hde, if_neg hbe, arcSum_of_isMiddleType hc hk4 hpos hdb,
      arcSum_of_isMiddleType hc hk4 hpos hde] at hedge
    have hnum : (arcNumber k d b : ZMod 2) + arcNumber k d e =
        layerReversal k b + layerReversal k e :=
      (by decide +kernel : ∀ (k : Fin 10) (d b e : Fin 4), 4 ≤ k.val → k.val < 7 → b ≠ e → d ≠ b →
        d ≠ e → (arcNumber k d b : ZMod 2) + arcNumber k d e =
          layerReversal k b + layerReversal k e) k d b e hk4 hk7 hbe hdb hde
    have hlayer : ∀ f : Fin 4, (pieceLayer x t k j f : ZMod 2) + layerReversal k f =
        (x (t, f.castLE (by norm_num)) : ZMod 2) + j + layerReversal k f * x (t, k) := by
      intro f
      have hkf : k.val ≠ f.val := by omega
      simp only [pieceLayer, layerReversal, hk7, true_and, hkf, ne_eq, not_false_eq_true, if_false]
      split_ifs with hr
      · simp
      · have hj' : j < x (t, k) := hj
        have hsum : x (t, k) - 1 - j + (j + 1) = x (t, k) := by omega
        have hcast := congrArg (Nat.cast : ℕ → ZMod 2) hsum
        push_cast at hcast ⊢
        rw [one_mul]
        exact (by decide : ∀ A J M X : ZMod 2, M + (J + 1) = X → A + M + 1 = A + J + X) _ _ _ _
          hcast
    show u t b + _ + layerReversal k b = u t e + _ + layerReversal k e
    rw [add_assoc, add_assoc, hlayer, hlayer]
    push_cast at hedge
    exact (by decide +kernel : ∀ ub ue jj xb xe xk rb re ab ae : ZMod 2, ab + ae = rb + re →
      xb + ab * xk + (xe + ae * xk) = ue - ub →
      ub + (xb + jj + rb * xk) = ue + (xe + jj + re * xk)) _ _ _ _ _ _ _ _ _ _ hnum hedge
  let ν : Fin n × Fin 10 × ℕ → ZMod 2 := fun p =>
    if h : ∃ ab : Fin 4 × Fin 4, arcNumber p.2.1 ab.1 ab.2 = 1 then col p h.choose.2 else 0
  refine ⟨ν, fun p q a b i hab hp hq1 hq => ?_⟩
  have key : ∀ (p : Fin n × Fin 10 × ℕ) (a b : Fin 4) (i : ℕ), IsPieceArc x p a b i →
      ν p + layerReversal p.2.1 b = u p.1 b + (i : ZMod 2) := by
    rintro p a b i ⟨hj, hab, rfl⟩
    have hex : ∃ ab : Fin 4 × Fin 4, arcNumber p.2.1 ab.1 ab.2 = 1 := ⟨(a, b), hab⟩
    rw [show ν p = col p b from (dif_pos hex).trans (hcol p _ a _ b hj hex.choose_spec hab)]
    simp only [col]
    rw [add_assoc, CharTwo.add_self_eq_zero, add_zero]
  rw [key p a b i hp, key q _ _ i hq, hq1, hu (p.1, a) b hab.symm]

/-- **Over oriented tetrahedra with exact parities no connected surface without octagon has Euler
characteristic one.** -/
theorem not_hasEulerCharacteristic_one_of_exact (hrev : g.HasNoReversedEdge) (hs : HasSigns g)
    (he : ∀ c : Fin n → Fin 4 → Fin 4 → ZMod 2, IsEdgeCocycle g c → IsExactCocycle g c)
    (hx : SolvesAll g.matchingEquations x) (hc : IsCompatible x) (ho : octagonCount x = 0)
    (hcon : g.IsConnectedCoordinates x) : ¬ g.HasEulerCharacteristic x 1 := by
  intro hχ
  obtain ⟨μ, hμ⟩ := hs
  have := HasEulerCharacteristic.even g ((g.solvesAll_matchingEquations_iff x).1 hx) hc hrev hχ
    hcon (apply_eq_zero_of_octagonCount ho)
    (isCoorientable_of_exact hc ho (he _ (isEdgeCocycle_edgeParity hx)))
    (μ := fun p => μ p.1) fun p q a b i _ _ hq _ => by rw [hq]; exact hμ (p.1, a)
  exact absurd this (by decide)

end NormalSurfaces
