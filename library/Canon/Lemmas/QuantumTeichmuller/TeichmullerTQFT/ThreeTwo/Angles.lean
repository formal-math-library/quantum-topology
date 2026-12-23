/-
The angles after a 3-2 move.
-/
import Canon.Lemmas.QuantumTeichmuller.TeichmullerTQFT.FiveTerm.Edges

/-!
# The angles after a 3-2 move

The angles of the three tetrahedra around a balanced edge determine angles of the two tetrahedra
that replace them.

## Main results

* `QuantumTeichmuller.exists_angles_of_balanced`
-/

open TuraevViro
open scoped Real

noncomputable section

namespace QuantumTeichmuller

open OrderedTriangulation

/-- A tetrahedron has no edge from a point to itself. -/
theorem fiveAngle_self (r b : Fin 5) (w : Fin 3 → ℝ) : fiveAngle r b b w = 0 :=
  Finset.sum_eq_zero fun s _ => if_neg fun hs => by
    have := congrArg Finset.card hs
    rw [Finset.card_image_of_injective _ Fin.succAbove_right_injective, s.2] at this
    simp at this

/-- The angles of a tetrahedron at the edges from one vertex have the same sum as all three. -/
theorem sum_fiveAngle {r b : Fin 5} (h : r ≠ b) (w : Fin 3 → ℝ) :
    ∑ z, fiveAngle r b z w = ∑ k, w k := by
  have key : ∀ r b : Fin 5, r ≠ b → ∀ k, (Finset.univ.filter fun z : Fin 5 =>
      b ≠ z ∧ oppositeIndex r b z = some k).card = 1 := by decide +kernel
  have h1 : ∀ z, fiveAngle r b z w =
      ∑ k, if b ≠ z ∧ oppositeIndex r b z = some k then w k else 0 := fun z => by
    rcases eq_or_ne b z with rfl | hz
    · simp [fiveAngle_self]
    · rw [fiveAngle_eq_oppositeIndex _ _ _ hz]
      rcases oppositeIndex r b z with _ | k <;> simp [hz]
  simp only [h1]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun k _ => by
    rw [← Finset.sum_filter, Finset.sum_const, key r b h k, one_smul]

/-- Opposite edges of a tetrahedron have the same angle. -/
theorem fiveAngle_opposite {r a b c d : Fin 5} (h : [r, a, b, c, d].Nodup) (w : Fin 3 → ℝ) :
    fiveAngle r a b w = fiveAngle r c d w := by
  have key : ∀ r a b c d : Fin 5, [r, a, b, c, d].Nodup →
      a ≠ b ∧ c ≠ d ∧ oppositeIndex r a b = oppositeIndex r c d := by decide +kernel
  obtain ⟨h1, h2, h3⟩ := key r a b c d h
  rw [fiveAngle_eq_oppositeIndex _ _ _ h1, fiveAngle_eq_oppositeIndex _ _ _ h2, h3]

/-- A tetrahedron has no edge at the point that it omits. -/
theorem fiveAngle_omitted (r b : Fin 5) (w : Fin 3 → ℝ) : fiveAngle r r b w = 0 :=
  Finset.sum_eq_zero fun s _ => if_neg fun hs => by
    have : r ∈ s.1.image r.succAbove := hs ▸ Finset.mem_insert_self _ _
    obtain ⟨k, -, hk⟩ := Finset.mem_image.1 this
    exact Fin.succAbove_ne _ _ hk

theorem fiveAngle_comm (r a b : Fin 5) (w : Fin 3 → ℝ) : fiveAngle r a b w = fiveAngle r b a w := by
  rw [fiveAngle, fiveAngle, Finset.pair_comm]

theorem fiveAngle_pos {r a b : Fin 5} (h : [r, a, b].Nodup) {w : Fin 3 → ℝ} (hw : ∀ k, 0 < w k) :
    0 < fiveAngle r a b w := by
  have key : ∀ r a b : Fin 5, [r, a, b].Nodup → a ≠ b ∧ ∃ k, oppositeIndex r a b = some k := by
    decide +kernel
  obtain ⟨h1, k, h2⟩ := key r a b h
  rw [fiveAngle_eq_oppositeIndex _ _ _ h1, h2]
  exact hw k

/-- A sum over the points other than `p` and `q`. -/
theorem sum_three_points {p q x y z : Fin 5} (h : [x, y, z, p, q].Nodup)
    (f : {r : Fin 5 // r ≠ p ∧ r ≠ q} → ℝ) (hx : x ≠ p ∧ x ≠ q) (hy : y ≠ p ∧ y ≠ q)
    (hz : z ≠ p ∧ z ≠ q) : ∑ r, f r = f ⟨x, hx⟩ + f ⟨y, hy⟩ + f ⟨z, hz⟩ := by
  have key : ∀ p q x y z : Fin 5, [x, y, z, p, q].Nodup → ∀ r, r ≠ p ∧ r ≠ q →
      r = x ∨ r = y ∨ r = z := by decide +kernel
  have hu : (Finset.univ : Finset {r : Fin 5 // r ≠ p ∧ r ≠ q}) =
      {⟨x, hx⟩, ⟨y, hy⟩, ⟨z, hz⟩} := by
    ext r
    simpa [Subtype.ext_iff] using key p q x y z h r r.2
  simp only [List.nodup_cons, List.mem_cons, not_or] at h
  rw [hu, Finset.sum_insert (by simp [h]), Finset.sum_pair (by simp [h]), add_assoc]

/-- A sum over all five points. -/
theorem sum_five_points {p q x y z : Fin 5} (h : [x, y, z, p, q].Nodup) (f : Fin 5 → ℝ) :
    ∑ r, f r = f x + f y + f z + f p + f q := by
  have hu : (Finset.univ : Finset (Fin 5)) = {x, y, z, p, q} := by
    have key : ∀ p q x y z : Fin 5, [x, y, z, p, q].Nodup → ∀ r,
        r = x ∨ r = y ∨ r = z ∨ r = p ∨ r = q := by decide +kernel
    ext r
    simpa using key p q x y z h r
  simp only [List.nodup_cons, List.mem_cons, not_or] at h
  rw [hu, Finset.sum_insert (by simp [h]), Finset.sum_insert (by simp [h]),
    Finset.sum_insert (by simp [h]), Finset.sum_pair (by simp [h])]
  ring

/-- A sum over two points. -/
theorem sum_two_points {p q : Fin 5} (hpq : p ≠ q) (f : {r : Fin 5 // r = p ∨ r = q} → ℝ) :
    ∑ r, f r = f ⟨p, Or.inl rfl⟩ + f ⟨q, Or.inr rfl⟩ := by
  have hu : (Finset.univ : Finset {r : Fin 5 // r = p ∨ r = q}) =
      {⟨p, Or.inl rfl⟩, ⟨q, Or.inr rfl⟩} := by
    ext r
    simpa [Subtype.ext_iff] using r.2
  rw [hu, Finset.sum_pair fun h => hpq (congrArg Subtype.val h)]

/-- **The angles after a 3-2 move**: for positive angles of the three tetrahedra around the edge
`pq`, with sum `2π` there, there are positive angles of the two tetrahedra with the same sums at the
nine other edges. -/
theorem exists_angles_of_balanced {p q : Fin 5} (hpq : p ≠ q)
    (w : {r : Fin 5 // r ≠ p ∧ r ≠ q} → Fin 3 → ℝ) (hpos : ∀ r k, 0 < w r k)
    (hsum : ∀ r, ∑ k, w r k = π) (h2π : ∑ r, fiveAngle r.1 p q (w r) = 2 * π) :
    ∃ v : {a : Fin 5 // a = p ∨ a = q} → Fin 3 → ℝ, (∀ a k, 0 < v a k) ∧ (∀ a, ∑ k, v a k = π) ∧
      ∀ i j : Fin 5, i ≠ j → ({i, j} : Finset (Fin 5)) ≠ {p, q} →
        ∑ r, fiveAngle r.1 i j (w r) = ∑ a, fiveAngle a.1 i j (v a) := by
  let S : Fin 5 → Fin 5 → ℝ := fun i j => ∑ r, fiveAngle r.1 i j (w r)
  let o : {a : Fin 5 // a = p ∨ a = q} → Fin 5 := fun a => if a.1 = p then q else p
  let v : {a : Fin 5 // a = p ∨ a = q} → Fin 3 → ℝ := fun a k =>
    ∑ z, if o a ≠ z ∧ oppositeIndex a.1 (o a) z = some k then S (o a) z else 0
  have hSo : ∀ z, S p z = S z p ∧ S q z = S z q := fun z =>
    ⟨Finset.sum_congr rfl fun r _ => fiveAngle_comm _ _ _ _,
      Finset.sum_congr rfl fun r _ => fiveAngle_comm _ _ _ _⟩
  have hoq : o ⟨p, Or.inl rfl⟩ = q := if_pos rfl
  have hop : o ⟨q, Or.inr rfl⟩ = p := if_neg hpq.symm
  have ho : ∀ a, (a.1 = p ∧ o a = q) ∨ (a.1 = q ∧ o a = p) := by
    rintro ⟨a, rfl | rfl⟩
    exacts [Or.inl ⟨rfl, hoq⟩, Or.inr ⟨rfl, hop⟩]
  -- the angle at an edge from `p` or `q` to another point
  have hv : ∀ a k, ∃ z, (z ≠ p ∧ z ≠ q) ∧ v a k = S (o a) z := by
    intro a k
    have key : ∀ a b : Fin 5, a ≠ b → ∀ k, ∃ z, (z ≠ a ∧ z ≠ b) ∧
        ∀ z', (b ≠ z' ∧ oppositeIndex a b z' = some k) ↔ z' = z := by decide +kernel
    obtain ⟨z, hz, hz'⟩ := key a.1 (o a)
      (by rcases ho a with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> simp [h1, h2, hpq, hpq.symm]) k
    refine ⟨z, ?_, ?_⟩
    · rcases ho a with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> simp_all
    · simp only [v, hz', Finset.sum_ite_eq', Finset.mem_univ, if_true]
  have hva : ∀ a z, z ≠ p → z ≠ q → fiveAngle a.1 (o a) z (v a) = S (o a) z := by
    intro a z hzp hzq
    have key : ∀ a b z : Fin 5, [a, b, z].Nodup → b ≠ z ∧ ∃ k, oppositeIndex a b z = some k ∧
        ∀ z', (b ≠ z' ∧ oppositeIndex a b z' = some k) ↔ z' = z := by decide +kernel
    obtain ⟨hne, k, hk, hz'⟩ := key a.1 (o a) z
      (by rcases ho a with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> simp [h1, h2, hpq, hpq.symm, hzp.symm, hzq.symm])
    rw [fiveAngle_eq_oppositeIndex _ _ _ hne, hk]
    simp only [Option.elim_some, v, hz', Finset.sum_ite_eq', Finset.mem_univ, if_true]
  have hvp := fun z h h' => hoq ▸ hva ⟨p, Or.inl rfl⟩ z h h'
  have hvq := fun z h h' => hop ▸ hva ⟨q, Or.inr rfl⟩ z h h'
  -- the three other points
  have hthree : ∃ x y z : Fin 5, [x, y, z, p, q].Nodup := by
    have key : ∀ p q : Fin 5, p ≠ q → ∃ x y z : Fin 5, [x, y, z, p, q].Nodup := by decide +kernel
    exact key p q hpq
  have hmem : ∀ {x y z : Fin 5}, [x, y, z, p, q].Nodup → (x ≠ p ∧ x ≠ q) ∧ (y ≠ p ∧ y ≠ q) ∧
      (z ≠ p ∧ z ≠ q) := fun h => by
    simp only [List.nodup_cons, List.mem_cons, not_or] at h
    tauto
  -- the sums at the edges from a point of the three
  have hvertex : ∀ {x y z : Fin 5} (h : [x, y, z, p, q].Nodup),
      fiveAngle y x p (w ⟨y, (hmem h).2.1⟩) + fiveAngle y x q (w ⟨y, (hmem h).2.1⟩) =
        π - fiveAngle y p q (w ⟨y, (hmem h).2.1⟩) := by
    intro x y z h
    have h1 := sum_fiveAngle (r := y) (b := x) (by rintro rfl; simp at h) (w ⟨y, (hmem h).2.1⟩)
    have h2 : [y, x, z, p, q].Nodup := by
      simp only [List.nodup_cons, List.mem_cons, not_or] at h ⊢
      tauto
    rw [sum_five_points h, hsum, fiveAngle_self, fiveAngle_comm y x y, fiveAngle_omitted,
      fiveAngle_opposite h2] at h1
    linarith
  have hxyz : ∀ {x y z : Fin 5}, [x, y, z, p, q].Nodup → S q x + S p x = S y z := by
    intro x y z h
    obtain ⟨hx, hy, hz⟩ := hmem h
    have h' : [x, z, y, p, q].Nodup := by
      simp only [List.nodup_cons, List.mem_cons, not_or] at h ⊢
      tauto
    have h1 := hvertex h
    have h2 := hvertex h'
    have h3 := fiveAngle_opposite h (w ⟨x, hx⟩)
    rw [sum_three_points h _ hx hy hz] at h2π
    simp only [S, sum_three_points h _ hx hy hz, fiveAngle_omitted, fiveAngle_comm _ p x,
      fiveAngle_comm _ q x, fiveAngle_comm z y z]
    linarith
  have hnine : ∀ b c : Fin 5, (b = p ∧ c = q ∨ b = q ∧ c = p) → ∀ {x y z : Fin 5},
      [x, y, z, p, q].Nodup → S b x + S b y + S b z = π := by
    intro b c hbc x y z h
    obtain ⟨hx, hy, hz⟩ := hmem h
    have h1 : ∀ r, fiveAngle r.1 b x (w r) + fiveAngle r.1 b y (w r) + fiveAngle r.1 b z (w r) =
        π - fiveAngle r.1 p q (w r) := fun r => by
      have h2 := sum_fiveAngle (r := r.1) (b := b)
        (by rcases hbc with ⟨rfl, -⟩ | ⟨rfl, -⟩; exacts [r.2.1, r.2.2]) (w r)
      rw [sum_five_points h, hsum] at h2
      rcases hbc with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · rw [fiveAngle_self] at h2
        linarith
      · rw [fiveAngle_self, fiveAngle_comm _ b c] at h2
        linarith
    calc S b x + S b y + S b z = ∑ r, (π - fiveAngle r.1 p q (w r)) := by
          simp only [S, ← Finset.sum_add_distrib, h1]
      _ = π := by
          rw [Finset.sum_sub_distrib, h2π, sum_three_points h _ hx hy hz]
          ring
  refine ⟨v, fun a k => ?_, fun a => ?_, ?_⟩
  · obtain ⟨z, hz, hv⟩ := hv a k
    have key : ∀ p q z : Fin 5, p ≠ q → z ≠ p ∧ z ≠ q → ∃ x y : Fin 5, [x, y, z, p, q].Nodup := by
      decide +kernel
    obtain ⟨x, y, h⟩ := key p q z hpq hz
    obtain ⟨hx, hy, hz⟩ := hmem h
    have h1 : ∀ b, (b = p ∨ b = q) → 0 < S b z := fun b hb => by
      have h2 : [x, b, z].Nodup ∧ [y, b, z].Nodup := by
        simp only [List.nodup_cons, List.mem_cons, not_or] at h ⊢
        rcases hb with rfl | rfl <;> (refine ⟨?_, ?_⟩ <;> simp [h, Ne.symm])
      simp only [S, sum_three_points h _ hx hy hz]
      rw [fiveAngle_comm z b z, fiveAngle_omitted, add_zero]
      exact add_pos (fiveAngle_pos h2.1 (hpos _)) (fiveAngle_pos h2.2 (hpos _))
    rw [hv]
    exact h1 _ ((ho a).symm.imp (fun h => h.2) fun h => h.2)
  · obtain ⟨x, y, z, h⟩ := hthree
    obtain ⟨hx, hy, hz⟩ := hmem h
    have hao : a.1 ≠ o a := by
      rcases ho a with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> simp [h1, h2, hpq, hpq.symm]
    rw [← sum_fiveAngle hao, sum_five_points h, hva a x hx.1 hx.2, hva a y hy.1 hy.2,
      hva a z hz.1 hz.2, hnine (o a) a.1 ((ho a).symm.imp And.symm And.symm) h]
    rcases ho a with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [h1, h2, fiveAngle_self, fiveAngle_comm p q p, fiveAngle_omitted]
      ring
    · rw [h1, h2, fiveAngle_self, fiveAngle_comm q p q, fiveAngle_omitted]
      ring
  · have hp : ∀ j, j ≠ p → j ≠ q → S p j = ∑ a, fiveAngle a.1 p j (v a) := fun j h1 h2 => by
      rw [sum_two_points hpq, fiveAngle_omitted, zero_add, hvq j h1 h2]
    have hq : ∀ j, j ≠ p → j ≠ q → S q j = ∑ a, fiveAngle a.1 q j (v a) := fun j h1 h2 => by
      rw [sum_two_points hpq, fiveAngle_omitted, add_zero, hvp j h1 h2]
    have hc : ∀ i j, S i j = ∑ a, fiveAngle a.1 i j (v a) →
        S j i = ∑ a, fiveAngle a.1 j i (v a) := fun i j h => by
      simp only [S, fiveAngle_comm _ j i] at h ⊢
      exact h
    intro i j hij hne
    change S i j = _
    by_cases hip : i = p
    · subst hip
      exact hp j hij.symm fun h => hne (by rw [h])
    by_cases hiq : i = q
    · subst hiq
      exact hq j (fun h => hne (by rw [h, Finset.pair_comm])) hij.symm
    by_cases hjp : j = p
    · subst hjp
      exact hc _ _ (hp i hij fun h => hne (by rw [h, Finset.pair_comm]))
    by_cases hjq : j = q
    · subst hjq
      exact hc _ _ (hq i (fun h => hne (by rw [h])) hij)
    have key : ∀ p q i j : Fin 5, [i, j, p, q].Nodup → ∃ x, [x, i, j, p, q].Nodup ∧
        [p, i, j, q, x].Nodup ∧ [q, i, j, p, x].Nodup := by decide +kernel
    obtain ⟨x, h1, h2, h3⟩ := key p q i j (by simp [*])
    obtain ⟨hx, -, -⟩ := hmem h1
    rw [sum_two_points hpq, fiveAngle_opposite h2, fiveAngle_opposite h3, hvp x hx.1 hx.2,
      hvq x hx.1 hx.2, hxyz h1]

end QuantumTeichmuller

end
