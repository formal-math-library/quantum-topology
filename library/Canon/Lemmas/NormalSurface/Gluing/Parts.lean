/-
The connected parts of a solution of the matching equations.
-/
import Canon.Lemmas.NormalSurface.Gluing.CellCounts
import Canon.Lemmas.NormalSurface.Gluing.LinkCoordinates
import Canon.Lemmas.NormalSurface.Gluing.PieceArcs

/-!
# Connected parts

A set of pieces that contains the neighbours of its members has the same number of arcs on both
sides of every face, so the numbers of its pieces solve the matching equations.  Hence a
compatible solution is a sum of connected ones.  The innermost triangles around a vertex are such
a set, so a connected solution that contains a vertex link is that link.

## Main results

* `TetrahedralGluing.exists_add_of_not_connected`: solutions that are not connected split.
* `TetrahedralGluing.eq_linkCoordinates_of_connected`: the part at a vertex.
-/

namespace TetrahedralGluing

open NormalSurface

variable {τ : Type} (g : TetrahedralGluing τ) {x : τ × Fin 10 → ℕ}

open scoped Classical in
/-- The pieces in a set that contains all neighbours of its members solve the matching
equations. -/
theorem arcSum_part_eq (hc : IsCompatible x)
    (hx : ∀ f b, arcSum x f b = arcSum x (g.partner f) (g.vertexMap f b))
    {R : Set (τ × Fin 10 × ℕ)} (hR : ∀ p q, g.PiecesAdjacent x p q → p ∈ R → q ∈ R)
    (f : τ × Fin 4) (b : Fin 4) :
    arcSum (fun p => ((Finset.range (x p)).filter fun j => (p.1, p.2, j) ∈ R).card) f b =
      arcSum (fun p => ((Finset.range (x p)).filter fun j => (p.1, p.2, j) ∈ R).card)
        (g.partner f) (g.vertexMap f b) := by
  let I (f : τ × Fin 4) (b : Fin 4) : Finset ℕ := (Finset.range (arcSum x f b)).filter fun i =>
    ∃ p ∈ R, p.1 = f.1 ∧ IsPieceArc x p f.2 b i
  have hcard : ∀ (f : τ × Fin 4) (b : Fin 4),
      arcSum (fun p => ((Finset.range (x p)).filter fun j => (p.1, p.2, j) ∈ R).card) f b =
        (I f b).card := by
    intro f b
    let S := (Finset.univ.filter fun k => arcNumber k f.2 b = 1).sigma fun k =>
      (Finset.range (x (f.1, k))).filter fun j => (f.1, k, j) ∈ R
    have hS : arcSum (fun p => ((Finset.range (x p)).filter fun j => (p.1, p.2, j) ∈ R).card) f b =
        S.card := by
      rw [Finset.card_sigma, Finset.sum_filter, arcSum]
      refine Finset.sum_congr rfl fun k _ => ?_
      have := arcNumber_le_one k f.2 b
      split_ifs with h
      · rw [h, one_mul]
      · rw [show arcNumber k f.2 b = 0 by omega, zero_mul]
    rw [hS]
    refine Finset.card_bij (fun p _ => pieceLayer x f.1 p.1 p.2 b) ?_ ?_ ?_
    · rintro ⟨k, j⟩ hp
      simp only [S, Finset.mem_sigma, Finset.mem_filter, Finset.mem_range, Finset.mem_univ,
        true_and] at hp
      have hpa : IsPieceArc x (f.1, k, j) f.2 b (pieceLayer x f.1 k j b) := ⟨hp.2.1, hp.1, rfl⟩
      simp only [I, Finset.mem_filter, Finset.mem_range]
      exact ⟨hpa.lt_arcSum, _, hp.2.2, rfl, hpa⟩
    · rintro ⟨k, j⟩ hp ⟨l, m⟩ hq he
      simp only [S, Finset.mem_sigma, Finset.mem_filter, Finset.mem_range, Finset.mem_univ,
        true_and] at hp hq
      have h := hc.isPieceArc_inj (p := (f.1, k, j)) (q := (f.1, l, m))
        (i := pieceLayer x f.1 k j b) ⟨hp.2.1, hp.1, rfl⟩ ⟨hq.2.1, hq.1, he.symm⟩ rfl
      simp only [Prod.mk.injEq, true_and] at h
      rw [h.1, h.2]
    · intro i hi
      simp only [I, Finset.mem_filter, Finset.mem_range] at hi
      obtain ⟨-, ⟨t, k, j⟩, hp, rfl, hj, hk, hl⟩ := hi
      exact ⟨⟨k, j⟩, by simpa [S] using ⟨hk, hj, hp⟩, hl⟩
  have hsub : ∀ (f : τ × Fin 4) (b : Fin 4), I f b ⊆ I (g.partner f) (g.vertexMap f b) := by
    intro f b i hi
    simp only [I, Finset.mem_filter, Finset.mem_range] at hi ⊢
    obtain ⟨hlt, p, hp, ht, hpa⟩ := hi
    rw [hx] at hlt
    obtain ⟨q, hq, hqa⟩ := hc.exists_isPieceArc hlt
    refine ⟨hlt, q, hR p q ⟨f.2, b, i, ne_of_arcNumber hpa.2.1, hpa, ?_⟩ hp, hq, hqa⟩
    rw [ht]
    exact ⟨hq, hqa⟩
  rw [hcard, hcard]
  congr 1
  refine (hsub f b).antisymm ?_
  have h := hsub (g.partner f) (g.vertexMap f b)
  rwa [g.partner_partner, g.vertexMap_partner, Equiv.Perm.inv_def, Equiv.symm_apply_apply] at h

/-- A compatible nonzero solution that is not connected is the sum of two nonzero solutions. -/
theorem exists_add_of_not_connected (hc : IsCompatible x)
    (hx : ∀ f b, arcSum x f b = arcSum x (g.partner f) (g.vertexMap f b)) (h0 : x ≠ 0)
    (hn : ¬ g.IsConnectedCoordinates x) :
    ∃ y z, x = y + z ∧ y ≠ 0 ∧ z ≠ 0 ∧
      (∀ f b, arcSum y f b = arcSum y (g.partner f) (g.vertexMap f b)) ∧
      ∀ f b, arcSum z f b = arcSum z (g.partner f) (g.vertexMap f b) := by
  classical
  obtain ⟨p, q, hp, hq, hpq⟩ : ∃ p q : τ × Fin 10 × ℕ, p.2.2 < x (p.1, p.2.1) ∧
      q.2.2 < x (q.1, q.2.1) ∧ ¬ Relation.ReflTransGen (g.PiecesAdjacent x) p q := by
    by_contra! h
    obtain ⟨k, hk⟩ := Function.ne_iff.1 h0
    exact hn ⟨⟨k, Nat.pos_of_ne_zero hk⟩, h⟩
  let R : Set (τ × Fin 10 × ℕ) := {r | Relation.ReflTransGen (g.PiecesAdjacent x) p r}
  let y : τ × Fin 10 → ℕ := fun r =>
    ((Finset.range (x r)).filter fun j => (r.1, r.2, j) ∈ R).card
  have hy := g.arcSum_part_eq hc hx (R := R) fun a b hab ha => ha.tail hab
  have hle : y ≤ x := fun r =>
    (Finset.card_filter_le _ _).trans (Finset.card_range _).le
  refine ⟨y, x - y, funext fun r => (Nat.add_sub_cancel' (hle r)).symm, ?_, ?_, hy, fun f b => ?_⟩
  · refine Function.ne_iff.2 ⟨(p.1, p.2.1), Finset.card_ne_zero.2 ⟨p.2.2, ?_⟩⟩
    simpa [R] using ⟨hp, Relation.ReflTransGen.refl⟩
  · refine Function.ne_iff.2 ⟨(q.1, q.2.1), Nat.sub_ne_zero_of_lt ?_⟩
    refine (Finset.card_lt_card
        (Finset.filter_ssubset.2 ⟨q.2.2, Finset.mem_range.2 hq, ?_⟩)).trans_eq
      (Finset.card_range _)
    exact hpq
  · have hsum : y + (x - y) = x := funext fun r => Nat.add_sub_cancel' (hle r)
    have h := hx f b
    rw [← hsum, arcSum_add, arcSum_add, hy f b] at h
    exact Nat.add_left_cancel h

/-- A connected solution that contains the link of a vertex is that link. -/
theorem eq_linkCoordinates_of_connected {v : g.space} (hv : ∃ t a, g.vertex t a = v)
    (hcon : g.IsConnectedCoordinates x) (hle : g.linkCoordinates v ≤ x) :
    x = g.linkCoordinates v := by
  classical
  let inner : τ × Fin 10 × ℕ → Prop := fun p =>
    p.2.2 = 0 ∧ ∃ h : p.2.1.val < 4, g.vertex p.1 ⟨p.2.1.val, h⟩ = v
  have hlink : ∀ t (k : Fin 10) (h : k.val < 4), g.vertex t ⟨k.val, h⟩ = v →
      g.linkCoordinates v (t, k) = 1 := fun t k h hk => by simp [linkCoordinates, h, hk]
  have hclosed : ∀ p q, g.PiecesAdjacent x p q → inner p → inner q := by
    rintro ⟨t, k, j⟩ ⟨t', l, m⟩ ⟨a, b, i, hab, ⟨-, hk, hi⟩, ht, ⟨-, hl, hi'⟩⟩ ⟨hj, h4, hkv⟩
    dsimp only at hk hi ht hl hi' hj hkv h4
    have hkb : k.val = b.val := (eq_or_isMiddleType_of_arcNumber hk).resolve_right (by
      unfold IsMiddleType
      omega)
    obtain rfl : b = ⟨k.val, h4⟩ := Fin.ext hkb.symm
    have hi0 : i = 0 := by rw [← hi, hj]; simp [pieceLayer]
    subst hi0
    set b' := g.vertexMap (t, a) ⟨k.val, h4⟩
    have hv' : g.vertex t' b' = v := by
      rw [ht, ← hkv]
      exact (Quot.sound ⟨a, by simp [hab], rfl, fun c => by simp [Pi.single_apply, b']⟩).symm
    have hpos : 1 ≤ x (t', b'.castLE (by norm_num)) :=
      (hlink t' (b'.castLE (by norm_num)) b'.isLt hv').symm.le.trans (hle _)
    rcases eq_or_isMiddleType_of_arcNumber hl with he | hm
    · simp only [pieceLayer, if_pos he] at hi'
      exact ⟨hi', he ▸ b'.isLt, by simpa [he] using hv'⟩
    · exfalso
      have hne : l.val ≠ b'.val := by
        unfold IsMiddleType at hm
        omega
      simp only [pieceLayer, if_neg hne] at hi'
      split_ifs at hi' <;> omega
  obtain ⟨t₀, a₀, ha₀⟩ := hv
  have h₀ : (0 : ℕ) < x (t₀, a₀.castLE (by norm_num)) :=
    lt_of_lt_of_le (by rw [hlink t₀ _ a₀.isLt ha₀]; exact one_pos) (hle _)
  have hall : ∀ t k j, j < x (t, k) → inner (t, k, j) := by
    intro t k j hj
    refine Relation.ReflTransGen.rec (motive := fun q _ => inner q) ⟨rfl, a₀.isLt, ha₀⟩
      (fun _ hbc ih => hclosed _ _ hbc ih)
      (hcon.2 (t₀, a₀.castLE (by norm_num), 0) (t, k, j) h₀ hj)
  refine funext fun ⟨t, k⟩ => le_antisymm ?_ (hle _)
  rcases Nat.eq_zero_or_pos (x (t, k)) with h | h
  · rw [h]
    exact Nat.zero_le _
  obtain ⟨hj, h4, hkv⟩ := hall t k (x (t, k) - 1) (by omega)
  rw [hlink t k h4 hkv]
  dsimp only at hj
  omega

end TetrahedralGluing
