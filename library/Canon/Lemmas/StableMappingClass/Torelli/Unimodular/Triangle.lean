/-
A transport composes along every triangle of adjacent vectors.
-/
import Canon.Lemmas.StableMappingClass.Torelli.Unimodular.Basic

/-!
# Every triangle composes

Let `z = s x + t y + d u` with `u` primitive and orthogonal to the adjacent pair `x`, `y`.  For
`d ≥ 2` the vertex `x' = x + s (d - 1) u` and a path of three steps from `y` to `z` reduce the
triangle to six triangles in which the multiple of `u` is smaller.

## Main results

* `StableMappingClass.Unimodular.IsTransport.triangle`
-/

namespace StableMappingClass.Unimodular

variable {V G : Type*} [AddCommGroup V] [Group G] {ω : LinearMap.BilinForm ℤ V} {τ : V → V → G}

/-- The combination `s x + t y + i u` is adjacent to `x` and to `y`. -/
theorem adj_combination (h : IsLattice ω) {a b u : V} {s t i : ℤ} (hab : Adj ω a b)
    (hau : ω a u = 0) (hbu : ω b u = 0) (hs : s = 1 ∨ s = -1) (ht : t = 1 ∨ t = -1) :
    Adj ω a (s • a + t • b + i • u) ∧ Adj ω b (s • a + t • b + i • u) := by
  simp only [Adj, map_add, map_zsmul, smul_eq_mul, h.alt, hau, hbu, h.swap a b]
  rcases hab with e | e <;> rcases hs with rfl | rfl <;> rcases ht with rfl | rfl <;> simp [e]

namespace IsTransport

/-- A transport composes along a triangle with a given multiple of a primitive vector. -/
theorem triangle_combination (hτ : IsTransport ω τ) (h : IsLattice ω) :
    ∀ (n : ℕ) (a b u : V) (s t i : ℤ), i.natAbs = n → Adj ω a b → ω a u = 0 → ω b u = 0 →
      IsPrimitive ω u → (s = 1 ∨ s = -1) → (t = 1 ∨ t = -1) →
      τ a b * τ b (s • a + t • b + i • u) = τ a (s • a + t • b + i • u) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    have big : ∀ (a b u : V) (s t i : ℤ), i.natAbs = n → 2 ≤ i → Adj ω a b → ω a u = 0 →
        ω b u = 0 → IsPrimitive ω u → (s = 1 ∨ s = -1) → (t = 1 ∨ t = -1) →
        τ a b * τ b (s • a + t • b + i • u) = τ a (s • a + t • b + i • u) := by
      intro a b u s t i hin hi hab hau hbu hu hs ht
      set a' := a + (s * (i - 1)) • u with ha'
      set p₁ := s • a + t • b + (i - 1) • u with hp₁
      set p₂ := s • a + (1 : ℤ) • p₁ + (1 : ℤ) • u with hp₂
      set w := s • a + t • b + i • u with hw
      have ha'u : ω a' u = 0 := by simp [ha', hau, h.alt]
      have hp₁u : ω p₁ u = 0 := by simp [hp₁, hau, hbu, h.alt]
      have hp₂u : ω p₂ u = 0 := by simp [hp₂, hau, hp₁u, h.alt]
      have hub : ω u b = 0 := by rw [h.swap b u, hbu, neg_zero]
      have ha'b : Adj ω a' b := by simpa [Adj, ha', hub] using hab
      have hap₁ : Adj ω a p₁ := (adj_combination h hab hau hbu hs ht).1
      have hap₂ : Adj ω a p₂ := (adj_combination h hap₁ hau hp₁u hs (Or.inl rfl)).1
      have e₁ : s • a' + t • b + (0 : ℤ) • u = p₁ := by
        simp only [ha', hp₁]; rcases hs with rfl | rfl <;> module
      have e₂ : s • a' + (1 : ℤ) • p₁ + (2 - i) • u = p₂ := by
        simp only [ha', hp₁, hp₂]; rcases hs with rfl | rfl <;> module
      have e₃ : (-s) • a + (1 : ℤ) • p₂ + (0 : ℤ) • u = w := by
        simp only [hp₁, hp₂, hw]; rcases hs with rfl | rfl <;> module
      have e₄ : (-s) • a' + (1 : ℤ) • p₂ + (i - 1) • u = w := by
        simp only [ha', hp₁, hp₂, hw]; rcases hs with rfl | rfl <;> module
      have e₅ : s • a' + t • b + (1 : ℤ) • u = w := by
        simp only [ha', hw]; rcases hs with rfl | rfl <;> module
      have ha'p₁ : Adj ω a' p₁ := e₁ ▸ (adj_combination h ha'b ha'u hbu hs ht).1
      have ha'p₂ : Adj ω a' p₂ :=
        e₂ ▸ (adj_combination h ha'p₁ ha'u hp₁u hs (Or.inl rfl)).1
      have lt₁ : (1 : ℤ).natAbs < n := by omega
      have lt₀ : (0 : ℤ).natAbs < n := by omega
      have lt₂ : (2 - i).natAbs < n := by omega
      have lt₃ : (i - 1).natAbs < n := by omega
      have hs' : -s = 1 ∨ -s = -1 := by omega
      have A := ih _ lt₁ a' b u s t 1 rfl ha'b ha'u hbu hu hs ht
      have B := ih _ lt₀ a' b u s t 0 rfl ha'b ha'u hbu hu hs ht
      have C := ih _ lt₂ a' p₁ u s 1 (2 - i) rfl ha'p₁ ha'u hp₁u hu hs (Or.inl rfl)
      have D := ih _ lt₃ a' p₂ u (-s) 1 (i - 1) rfl ha'p₂ ha'u hp₂u hu hs' (Or.inl rfl)
      have B' := ih _ lt₃ a b u s t (i - 1) rfl hab hau hbu hu hs ht
      have C' := ih _ lt₁ a p₁ u s 1 1 rfl hap₁ hau hp₁u hu hs (Or.inl rfl)
      have D' := ih _ lt₀ a p₂ u (-s) 1 0 rfl hap₂ hau hp₂u hu hs' (Or.inl rfl)
      rw [e₁] at B
      rw [e₂] at C
      rw [e₄] at D
      rw [e₅] at A
      rw [← hp₁] at B'
      rw [← hp₂] at C'
      rw [e₃] at D'
      have key : τ b w = τ b p₁ * τ p₁ p₂ * τ p₂ w := by
        have : τ a' b * τ b w = τ a' b * (τ b p₁ * τ p₁ p₂ * τ p₂ w) := by
          rw [A, ← mul_assoc, ← mul_assoc, B, C, D]
        exact mul_left_cancel this
      rw [key, ← mul_assoc, ← mul_assoc, B', C', D']
    intro a b u s t i hin hab hau hbu hu hs ht
    by_cases h2 : 2 ≤ i
    · exact big a b u s t i hin h2 hab hau hbu hu hs ht
    by_cases h2' : i ≤ -2
    · have := big a b (-u) s t (-i) (by omega) (by omega) hab (by simp [hau]) (by simp [hbu])
        hu.neg hs ht
      simpa [neg_smul, smul_neg] using this
    · obtain ⟨haz, hbz⟩ := adj_combination (i := i) h hab hau hbu hs ht
      refine hτ.small _ _ _ ⟨hab, hbz, haz, s, t, i • u, rfl, by simp [hau], by simp [hbu], ?_⟩
      obtain rfl | rfl | rfl : i = -1 ∨ i = 0 ∨ i = 1 := by omega
      · exact Or.inr (by simpa using hu.neg)
      · exact Or.inl (zero_smul ℤ u)
      · exact Or.inr (by simpa using hu)

/-- A transport composes along every triangle of pairwise adjacent vectors. -/
theorem triangle (hτ : IsTransport ω τ) (h : IsLattice ω) {x y z : V} (hxy : Adj ω x y)
    (hyz : Adj ω y z) (hxz : Adj ω x z) : τ x y * τ y z = τ x z := by
  set s := ω x y * ω z y with hs
  set t := ω x y * ω x z with ht
  set r := z - s • x - t • y with hr
  have hz : z = s • x + t • y + r := by rw [hr]; abel
  have hxr : ω x r = 0 := by
    simp only [hr, map_sub, map_zsmul, smul_eq_mul, h.alt, ht]
    linear_combination (-ω x z) * hxy.mul_self
  have hyr : ω y r = 0 := by
    simp only [hr, map_sub, map_zsmul, smul_eq_mul, h.alt, hs, h.swap x y, h.swap y z]
    linear_combination (-ω y z) * hxy.mul_self
  by_cases hr0 : r = 0
  · exact hτ.small _ _ _ ⟨hxy, hyz, hxz, s, t, r, hz, hxr, hyr, Or.inl hr0⟩
  obtain ⟨d, u, hd, hdu, hu⟩ := h.divides r hr0
  have perp : ∀ v, ω v r = 0 → ω v u = 0 := fun v hv => by
    rw [hdu, map_zsmul, smul_eq_mul] at hv
    exact (mul_eq_zero.1 hv).resolve_left (ne_of_gt hd)
  have hs1 : s = 1 ∨ s = -1 := by
    rcases hxy with e | e <;> rcases h.adj_symm hyz with e' | e' <;> simp [hs, e, e']
  have ht1 : t = 1 ∨ t = -1 := by
    rcases hxy with e | e <;> rcases hxz with e' | e' <;> simp [ht, e, e']
  rw [hdu] at hz
  rw [hz]
  exact triangle_combination hτ h _ x y u s t d rfl hxy (perp x hxr) (perp y hyr) hu hs1 ht1

end IsTransport

end StableMappingClass.Unimodular
