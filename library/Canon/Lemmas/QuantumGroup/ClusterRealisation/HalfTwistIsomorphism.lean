import Canon.Lemmas.QuantumGroup.ClusterRealisation.HalfTwistExchange

/-!
# The half twist as the isomorphism of quivers that preserves the frozen vertices

The quiver of the twice punctured disc has no automorphism other than the identity that fixes its
frozen vertices: row by row, a vertex of a triangle is the only unfixed source or target of the
arrows at a fixed vertex.  So the permutation of the half twist is the only isomorphism of the
quiver with the mutated one that preserves the frozen vertices.

## Main result

* `QuantumGroup.ClusterRealisation.isHalfTwistPermutation_iff_isomorphism`.
-/

namespace QuantumGroup.ClusterRealisation

open Cluster FlipSeed

variable {n : ℕ} {σ : Equiv.Perm (TwiceVertex n)}

/-- The quiver is the sum of those of the four triangles. -/
theorem twiceMatrix_eq_fin_sum (a b : TwiceVertex n) :
    twiceMatrix n a b = ∑ t, triangleQuiver (initialTriangle n t) a b := by
  simp only [twiceMatrix_eq_sum, Matrix.add_apply, Fin.sum_univ_four]

/-- The labels of a triangle are distinct. -/
theorem initialTriangle_injective (t : Fin 4) : Function.Injective (initialTriangle n t) := by
  intro p r h
  have h := congrArg vertexCode h
  have := p.sum_eq; have := r.sum_eq; have := p.x_lt; have := r.x_lt
  have key : p.x = r.x ∧ p.y = r.y := by
    fin_cases t <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, code_initial_zero, code_initial_one,
      code_initial_two, code_initial_three] at h <;>
    split_ifs at h <;> simp [Prod.ext_iff] at h <;> omega
  ext <;> omega

/-- An arrow between two vertices is one of a triangle. -/
theorem exists_of_twiceMatrix_pos {a b : TwiceVertex n} (h : 0 < twiceMatrix n a b) :
    ∃ t p r, initialTriangle n t p = a ∧ initialTriangle n t r = b ∧
      0 < triangleMatrix (n + 1) p r := by
  rw [twiceMatrix_eq_fin_sum] at h
  obtain ⟨t, -, ht⟩ := Finset.exists_lt_of_sum_lt (s := Finset.univ) (f := fun _ : Fin 4 => (0 : ℤ))
    (g := fun t => triangleQuiver (initialTriangle n t) a b) (by simpa using h)
  by_cases ha : ∃ p, initialTriangle n t p = a
  · by_cases hb : ∃ r, initialTriangle n t r = b
    · obtain ⟨p, rfl⟩ := ha
      obtain ⟨r, rfl⟩ := hb
      exact ⟨t, p, r, rfl, rfl, by
        rwa [triangleQuiver, amalgamate_apply _ (initialTriangle_injective t)] at ht⟩
    · exact absurd (triangleQuiver_eq_zero _ (not_exists.1 hb) a).2 ht.ne'
  · exact absurd (triangleQuiver_eq_zero _ (not_exists.1 ha) b).1 ht.ne'

/-- The arrows between two vertices that lie together in one triangle alone. -/
theorem twiceMatrix_initialTriangle {t : Fin 4} {p r : TriangleVertex (n + 1)}
    (h : ∀ s p' r', initialTriangle n s p' = initialTriangle n t p →
      initialTriangle n s r' = initialTriangle n t r → s = t) :
    twiceMatrix n (initialTriangle n t p) (initialTriangle n t r) =
      triangleMatrix (n + 1) p r := by
  rw [twiceMatrix_eq_fin_sum, Finset.sum_eq_single t, triangleQuiver,
    amalgamate_apply _ (initialTriangle_injective t)]
  · intro s _ hs
    by_cases hp : ∃ p', initialTriangle n s p' = initialTriangle n t p
    · obtain ⟨p', hp⟩ := hp
      exact (triangleQuiver_eq_zero _ (fun r' hr => hs (h s p' r' hp hr)) _).2
    · exact (triangleQuiver_eq_zero _ (not_exists.1 hp) _).1
  · simp

/-- An automorphism that fixes a vertex and all other targets of its arrows fixes the last one. -/
theorem fixed_of_row (hσ : ∀ a b, twiceMatrix n (σ a) (σ b) = twiceMatrix n a b)
    {a x : TwiceVertex n} (ha : σ a = a) (hx : 0 < twiceMatrix n a x)
    (h : ∀ y, 0 < twiceMatrix n a y → y = x ∨ σ y = y) : σ x = x := by
  have := hσ a x
  rw [ha] at this
  exact (h (σ x) (this.symm ▸ hx)).elim id fun e => σ.injective e

/-- An automorphism that fixes a vertex and all other sources of its arrows fixes the last one. -/
theorem fixed_of_column (hσ : ∀ a b, twiceMatrix n (σ a) (σ b) = twiceMatrix n a b)
    {a x : TwiceVertex n} (ha : σ a = a) (hx : 0 < twiceMatrix n x a)
    (h : ∀ y, 0 < twiceMatrix n y a → y = x ∨ σ y = y) : σ x = x := by
  have := hσ x a
  rw [ha] at this
  exact (h (σ x) (this.symm ▸ hx)).elim id fun e => σ.injective e

/-- The arrows of a triangle. -/
theorem triangleArrow_pos {m : ℕ} {p r : TriangleVertex m} :
    0 < triangleArrow p r ↔ (r.x + 1 = p.x ∧ r.y = p.y + 1) ∨ (r.x = p.x ∧ r.y + 1 = p.y) ∨
      (r.x = p.x + 1 ∧ r.y = p.y) := by
  have := p.sum_eq; have := r.sum_eq
  rw [triangleArrow]
  split_ifs with h <;> simp only [one_pos, two_pos, lt_irrefl, true_iff, false_iff] <;> omega

/-- The sources of the arrows at a vertex of a triangle. -/
theorem triangleMatrix_pos {m : ℕ} {p r : TriangleVertex m} :
    0 < triangleMatrix m p r ↔ (p.x + 1 = r.x ∧ p.y = r.y + 1) ∨ (p.x = r.x ∧ p.y + 1 = r.y) ∨
      (p.x = r.x + 1 ∧ p.y = r.y) := by
  have h₀ : ∀ p r : TriangleVertex m, 0 ≤ triangleArrow p r := fun p r => by
    rw [triangleArrow]; split_ifs <;> decide
  rw [triangleMatrix_apply, ← triangleArrow_pos]
  refine ⟨fun h => by have := h₀ p r; omega, fun h => ?_⟩
  have h' : ¬ 0 < triangleArrow p r := by rw [triangleArrow_pos] at h ⊢; omega
  have := h₀ p r
  omega

/-- The automorphism fixes the outer triangles. -/
theorem fixed_outer (hσ : ∀ a b, twiceMatrix n (σ a) (σ b) = twiceMatrix n a b) {t : Fin 4}
    (ht : t = 0 ∨ t = 3) (h : ∀ p, p.x = 0 → σ (initialTriangle n t p) = initialTriangle n t p)
    (p : TriangleVertex (n + 1)) : σ (initialTriangle n t p) = initialTriangle n t p := by
  have only : ∀ (s : Fin 4) (p q : TriangleVertex (n + 1)), 0 < p.y → 0 < p.z →
      initialTriangle n s q = initialTriangle n t p → s = t := by
    intro s p q hy hz e
    have e := congrArg vertexCode e
    have := p.sum_eq; have := q.sum_eq; have := p.x_lt; have := q.x_lt
    rcases ht with rfl | rfl <;> fin_cases s <;>
      simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, code_initial_zero, code_initial_one,
        code_initial_two, code_initial_three] at e <;>
      split_ifs at e <;> simp [Prod.ext_iff] at e ⊢ <;> omega
  generalize hk : p.x = k
  induction k using Nat.strong_induction_on generalizing p with
  | _ k ih =>
    obtain _ | k := k
    · exact h p hk
    have := p.sum_eq; have := p.x_lt
    obtain hz | hz := Nat.eq_zero_or_pos p.z
    · refine fixed_of_column hσ (a := initialTriangle n t (.of k p.y 1 (by omega)))
        (ih k k.lt_succ_self _ rfl) ?_ fun y hy => ?_
      · rw [twiceMatrix_initialTriangle fun s _ r' _ h =>
          only s _ r' (by simp only; omega) (by simp) h, triangleMatrix_pos]
        exact Or.inr (Or.inr ⟨hk, rfl⟩)
      · obtain ⟨s, q, r, rfl, hr, h⟩ := exists_of_twiceMatrix_pos hy
        obtain rfl := only s _ r (by simp only; omega) (by simp) hr
        obtain rfl := initialTriangle_injective s hr
        rw [triangleMatrix_pos] at h
        have := q.sum_eq
        simp only at h
        by_cases hq : q.x ≤ k
        · exact Or.inr (ih q.x (by omega) q rfl)
        · exact Or.inl (congrArg _ (TriangleVertex.ext (by omega) (by omega) (by omega)))
    · refine fixed_of_row hσ (a := initialTriangle n t (.of k (p.y + 1) p.z (by omega)))
        (ih k k.lt_succ_self _ rfl) ?_ fun y hy => ?_
      · rw [twiceMatrix_initialTriangle fun s p' _ h _ =>
          only s _ p' (by simp) (by exact hz) h, triangleMatrix_pos]
        exact Or.inl ⟨hk.symm, rfl⟩
      · obtain ⟨s, r, q, hr, rfl, h⟩ := exists_of_twiceMatrix_pos hy
        obtain rfl := only s _ r (by simp) (by exact hz) hr
        obtain rfl := initialTriangle_injective s hr
        rw [triangleMatrix_pos] at h
        have := q.sum_eq
        simp only at h
        by_cases hq : q.x ≤ k
        · exact Or.inr (ih q.x (by omega) q rfl)
        · exact Or.inl (congrArg _ (TriangleVertex.ext (by omega) (by omega) (by omega)))

/-- An automorphism that fixes an outer triangle fixes the inner one next to it. -/
theorem fixed_inner (hσ : ∀ a b, twiceMatrix n (σ a) (σ b) = twiceMatrix n a b) {o i : Fin 4}
    (hoi : o = 0 ∧ i = 1 ∨ o = 3 ∧ i = 2)
    (h : ∀ p, σ (initialTriangle n o p) = initialTriangle n o p) (p : TriangleVertex (n + 1)) :
    σ (initialTriangle n i p) = initialTriangle n i p := by
  have glue : ∀ p : TriangleVertex (n + 1), p.y = 0 ∨ p.z = 0 →
      σ (initialTriangle n i p) = initialTriangle n i p := by
    intro p hp
    have := p.sum_eq; have := p.x_lt; have := p.y_lt; have := p.z_lt
    rw [← show initialTriangle n o (.of p.x p.z p.y (by omega)) = initialTriangle n i p from
      vertexCode_injective ?_, h]
    rcases hoi with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      simp only [code_initial_zero, code_initial_one, code_initial_two, code_initial_three] <;>
      split_ifs <;> simp [Prod.ext_iff] <;> omega
  have near : ∀ (s : Fin 4) (a b : TriangleVertex (n + 1)), 0 < a.x →
      initialTriangle n s b = initialTriangle n i a → s = i ∨ s = o := by
    intro s a b ha e
    have e := congrArg vertexCode e
    have := a.sum_eq; have := b.sum_eq; have := a.x_lt; have := b.x_lt
    rcases hoi with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> fin_cases s <;>
      simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, code_initial_zero, code_initial_one,
        code_initial_two, code_initial_three] at e <;>
      split_ifs at e <;> simp [Prod.ext_iff] at e ⊢ <;> omega
  have apart : ∀ p q : TriangleVertex (n + 1), 0 < p.y → 0 < p.z →
      initialTriangle n o q ≠ initialTriangle n i p := by
    intro p q hy hz e
    have e := congrArg vertexCode e
    have := p.sum_eq; have := q.sum_eq; have := p.x_lt; have := q.x_lt
    rcases hoi with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      simp only [code_initial_zero, code_initial_one, code_initial_two, code_initial_three] at e <;>
      split_ifs at e <;> simp [Prod.ext_iff] at e <;> omega
  generalize hk : p.y = k
  induction k using Nat.strong_induction_on generalizing p with
  | _ k ih =>
    obtain _ | k := k
    · exact glue p (Or.inl hk)
    have := p.sum_eq; have := p.y_lt
    obtain hz | hz := Nat.eq_zero_or_pos p.z
    · exact glue p (Or.inr hz)
    refine fixed_of_column hσ (a := initialTriangle n i (.of (p.x + 1) k p.z (by omega)))
      (ih k k.lt_succ_self _ rfl) ?_ fun y hy => ?_
    · rw [twiceMatrix_initialTriangle fun s p' r' h h' =>
        (near s _ r' (by simp) h').resolve_right fun e => apart p p' (by omega) hz (e ▸ h),
        triangleMatrix_pos]
      exact Or.inl ⟨rfl, hk⟩
    · obtain ⟨s, q, r, rfl, hr, h'⟩ := exists_of_twiceMatrix_pos hy
      obtain rfl | rfl := near s _ r (by simp) hr
      · obtain rfl := initialTriangle_injective s hr
        rw [triangleMatrix_pos] at h'
        have := q.sum_eq
        simp only at h'
        by_cases hq : q.y ≤ k
        · exact Or.inr (ih q.y (by omega) q rfl)
        · exact Or.inl (congrArg _ (TriangleVertex.ext (by omega) (by omega) (by omega)))
      · exact Or.inr (h q)

/-- **An automorphism of the quiver that preserves all frozen vertices is the identity.** -/
theorem eq_one_of_preserves_frozen
    (hσ : ∀ a b, twiceExchange n (σ a) (σ b) = twiceExchange n a b)
    (h : ∀ a, IsFrozen a → σ a = a) : σ = 1 := by
  have hW : ∀ a b, twiceMatrix n (σ a) (σ b) = twiceMatrix n a b := fun a b => by
    have := hσ b a
    simp only [twiceExchange] at this
    exact_mod_cast (div_left_inj' two_ne_zero).1 this
  have outer : ∀ t : Fin 4, t = 0 ∨ t = 3 → ∀ p : TriangleVertex (n + 1),
      σ (initialTriangle n t p) = initialTriangle n t p := fun t ht p =>
    fixed_outer hW ht (fun p hp => h _ (by
      have := p.sum_eq; have := p.z_lt
      have hy : 0 < p.y := by omega
      rcases ht with rfl | rfl
      · exact Or.inl ⟨discLabel n false p, rfl, by simp [discLabel, hy],
          by simp [IsBoundary, discLabel, hy, hp]⟩
      · exact Or.inr ⟨discLabel n true p, by simp [initialTriangle, amalgMap, discLabel, hy],
          by simp [discLabel, hy], by simp [IsBoundary, discLabel, hy, hp]⟩)) p
  ext1 a
  rw [← initialTriangle_vertex a, Equiv.Perm.one_apply]
  generalize vertexTriangle a.val = t
  fin_cases t
  exacts [outer 0 (Or.inl rfl) _, fixed_inner hW (Or.inl ⟨rfl, rfl⟩) (outer 0 (Or.inl rfl)) _,
    fixed_inner hW (Or.inr ⟨rfl, rfl⟩) (outer 3 (Or.inr rfl)) _, outer 3 (Or.inr rfl) _]

/-- The half twist preserves all frozen vertices. -/
theorem IsHalfTwistPermutation.apply_of_isFrozen (hσ : IsHalfTwistPermutation n σ)
    {a : TwiceVertex n} (ha : IsFrozen a) : σ a = a := by
  have e := initialTriangle_vertex a
  obtain ⟨b, hb, hs, hx⟩ | ⟨b, hb, hs, hx⟩ := ha <;> (
    rw [hb] at e
    simp only [vertexTriangle, vertexPoint, hs, if_true, Bool.false_eq_true, if_false] at e
    have := b.pos
    change b.point.x = 0 at hx
    rw [← e, hσ]
    refine vertexCode_injective ?_
    simp only [twistedTriangle, Matrix.cons_val, TriangleVertex.fromCAB, code_upper_second,
      code_upper_third, code_initial_zero, code_initial_three]
    simp [hx, this])

/-- **The permutation of the half twist is the isomorphism of the quiver with the mutated one that
preserves all frozen vertices.** -/
theorem isHalfTwistPermutation_iff_isomorphism :
    IsHalfTwistPermutation n σ ↔
      (∀ a b, mutatedExchange (twiceExchange n) (halfTwistMutations n) (σ a) (σ b) =
        twiceExchange n a b) ∧ ∀ a, IsFrozen a → σ a = a := by
  have iso : ∀ {τ : Equiv.Perm (TwiceVertex n)}, IsHalfTwistPermutation n τ → ∀ a b,
      mutatedExchange (twiceExchange n) (halfTwistMutations n) (τ a) (τ b) =
        twiceExchange n a b := by
    intro τ hτ a b
    have := (vertexPoint a.val).valid
    exact mutatedExchange_halfTwist (by omega) hτ a b
  refine ⟨fun h => ⟨iso h, fun a => h.apply_of_isFrozen⟩, fun h => ?_⟩
  obtain ⟨τ, hτ⟩ := exists_isHalfTwistPermutation n
  have key : τ⁻¹ * σ = 1 := eq_one_of_preserves_frozen
    (fun a b => by rw [← iso hτ, ← h.1 a b]; simp)
    fun a ha => by rw [Equiv.Perm.mul_apply, h.2 a ha, Equiv.Perm.inv_eq_iff_eq,
      hτ.apply_of_isFrozen ha]
  rwa [← inv_mul_eq_one.1 key]

end QuantumGroup.ClusterRealisation
