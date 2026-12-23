/-
Squares in bordered Seifert groups of large bases do not all commute.
-/
import Canon.Lemmas.LowDimensionalTopology.SeifertBordered.Torsion

/-!
# Squares in bordered Seifert groups

Over a large bordered base the group modulo the fibre is a free product with a factor and a word
in other factors, whose square with that factor makes two reduced words.  So two squares do not
commute.

## Main results

* `LowDimensionalTopology.SeifertBordered.IsLarge.exists_not_commute_sq`.
-/

open NormalSurfaces.SeifertClass Monoid Monoid.CoprodI

namespace LowDimensionalTopology.SeifertBordered

/-- A reduced word that avoids a factor at both ends does not commute with its conjugate by a
letter of that factor. -/
theorem not_commute_neWord_conj {ι : Type*} {G : ι → Type*} [∀ i, Group (G i)] {i i' j : ι}
    (w : NeWord G i i') (hij : i ≠ j) (hi'j : i' ≠ j) {b : G j} (hb : b ≠ 1) :
    ¬ Commute w.prod (of b * w.prod * (of b)⁻¹) := fun h => by
  classical
  let q := NeWord.singleton b hb
  let q' := NeWord.singleton b⁻¹ (inv_ne_one.2 hb)
  let v := ((w.append hi'j q).append hij.symm w).append hi'j q'
  let v' := ((q.append hij.symm w).append hi'j q').append hij.symm w
  have he : v.prod = v'.prod := by
    have h' := h.eq
    simp only [v, v', q, q', NeWord.append_prod, NeWord.prod_singleton, map_inv]
    simpa only [mul_assoc] using h'
  have h2 : v.toWord = v'.toWord := by
    rw [← Word.prod_smul_empty v.toWord, ← Word.prod_smul_empty v'.toWord]
    exact congrArg (· • Word.empty) he
  have h3 : v.toList.head? = v'.toList.head? :=
    congrArg (fun x : Word G => x.toList.head?) h2
  rw [v.toList_head?, v'.toList_head?, Option.some.injEq] at h3
  exact hij (congrArg Sigma.fst h3)

variable {ε : Bool} {g r m : ℕ} {α : Fin r → ℕ}

/-- The generator of a factor is not trivial unless its order is one. -/
theorem factorGen_ne_one {x : Fin r ⊕ (Fin m ⊕ Fin g × cond ε Bool Unit)}
    (h : factorOrder ε g m α x ≠ 1) :
    (Multiplicative.ofAdd 1 : Multiplicative (ZMod (factorOrder ε g m α x))) ≠ 1 := fun e => by
  have e' : ((1 : ℕ) : ZMod (factorOrder ε g m α x)) = 0 :=
    Nat.cast_one.trans (congrArg Multiplicative.toAdd e)
  exact h (Nat.dvd_one.1 ((ZMod.natCast_eq_zero_iff _ _).1 e'))

/-- The square of the generator of a factor is not trivial when its order exceeds two or is
zero. -/
theorem factorGen_mul_self_ne_one {x : Fin r ⊕ (Fin m ⊕ Fin g × cond ε Bool Unit)}
    (h : factorOrder ε g m α x = 0 ∨ 3 ≤ factorOrder ε g m α x) :
    (Multiplicative.ofAdd 1 * Multiplicative.ofAdd 1 :
      Multiplicative (ZMod (factorOrder ε g m α x))) ≠ 1 := fun e => by
  have e' : ((2 : ℕ) : ZMod (factorOrder ε g m α x)) = 0 := by
    rw [Nat.cast_ofNat, ← one_add_one_eq_two]
    exact congrArg Multiplicative.toAdd e
  have := (ZMod.natCast_eq_zero_iff _ _).1 e'
  rcases h with h | h
  · rw [h, zero_dvd_iff] at this
    omega
  · have := Nat.le_of_dvd two_pos this
    omega

/-- **Two squares do not commute** over a large bordered base. -/
theorem IsLarge.exists_not_commute_sq {n : ℕ} {β : Fin r → ℤ} (hL : IsLarge ε g n α) :
    ∃ a b : BorderedGroup ε g n α β, ¬ Commute (a * a) (b * b) := by
  classical
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hL.bordered
  obtain ⟨ρ, hρ, -, -⟩ := exists_toFreeProduct ε g m α β
  suffices h : ∃ a b : FactorProduct ε g m α, ¬ Commute (a * a) (b * b) by
    obtain ⟨a, b, hab⟩ := h
    obtain ⟨a', rfl⟩ := hρ a
    obtain ⟨b', rfl⟩ := hρ b
    exact ⟨a', b', fun h => hab (by simpa only [map_mul] using h.map ρ)⟩
  have hne : ∀ x, factorOrder ε g m α x ≠ 1 := by
    rintro (i | x)
    · have := hL.two_le i
      simp [factorOrder]
      omega
    · simp [factorOrder]
  let M := fun x => Multiplicative (ZMod (factorOrder ε g m α x))
  let u : ∀ x, M x := fun x => Multiplicative.ofAdd 1
  by_cases h : ∃ x y, x ≠ y ∧ (factorOrder ε g m α x = 0 ∨ 3 ≤ factorOrder ε g m α x)
  · obtain ⟨x, y, hxy, hx⟩ := h
    refine ⟨of (M := M) (u x), of (M := M) (u y) * of (M := M) (u x) * (of (M := M) (u y))⁻¹, ?_⟩
    have := not_commute_neWord_conj
        (NeWord.singleton (M := M) (u x * u x) (factorGen_mul_self_ne_one hx))
      (G := M) hxy hxy (b := u y) (factorGen_ne_one (hne y))
    rw [NeWord.prod_singleton, map_mul] at this
    convert this using 2
    group
  · push Not at h
    have hone : ∀ x y, factorOrder ε g m α x = 0 → x = y := fun x y hx => by
      by_contra hxy
      exact (h x y hxy).1 hx
    have htwo : ∀ i j, i ≠ j → α i = 2 := fun i j hij => by
      have h1 := h (.inl i) (.inl j) (fun e => hij (Sum.inl_injective e))
      have := hL.two_le i
      simp only [factorOrder, Sum.elim_inl] at h1
      omega
    have hg : g = 0 := by
      by_contra hg
      cases hε : ε
      · subst hε
        by_cases hg1 : g = 1
        · have := hL.projective rfl hg1
          rcases r with _ | r
          · exact nomatch (hone (.inr (.inr (⟨0, by omega⟩, ())))
              (.inr (.inl ⟨0, by omega⟩)) rfl)
          · exact nomatch (hone (.inr (.inr (⟨0, by omega⟩, ()))) (.inl 0) rfl)
        · have := hone (.inr (.inr (⟨0, by omega⟩, ()))) (.inr (.inr (⟨1, by omega⟩, ()))) rfl
          simp at this
      · subst hε
        have := hone (.inr (.inr (⟨0, by omega⟩, true))) (.inr (.inr (⟨0, by omega⟩, false))) rfl
        simp at this
    have hε : ε = true := by
      cases hε : ε
      · have := hL.crosscap hε
        omega
      · rfl
    have hm : m = 0 := by
      by_contra hm
      have h3 := hL.sphere hε hg
      rcases r with _ | r
      · exact absurd (hone (.inr (.inl ⟨0, by omega⟩)) (.inr (.inl ⟨1, by omega⟩)) rfl) (by simp)
      · exact nomatch (hone (.inr (.inl ⟨0, by omega⟩)) (.inl 0) rfl)
    have hr : 3 ≤ r := by
      have := hL.sphere hε hg
      by_contra hr
      obtain ⟨i, hi⟩ := hL.notTwoTwo hε hg (by omega) (by omega)
      obtain ⟨j, hj⟩ : ∃ j, j ≠ i := by
        have : Nontrivial (Fin r) := Fin.nontrivial_iff_two_le.2 (by omega)
        exact exists_ne i
      have := htwo i j hj.symm
      omega
    let x : Fin r ⊕ (Fin m ⊕ Fin g × cond ε Bool Unit) := .inl ⟨0, by omega⟩
    let y : Fin r ⊕ (Fin m ⊕ Fin g × cond ε Bool Unit) := .inl ⟨1, by omega⟩
    let z : Fin r ⊕ (Fin m ⊕ Fin g × cond ε Bool Unit) := .inl ⟨2, by omega⟩
    have hxy : x ≠ y := by simp [x, y]
    have hxz : x ≠ z := by simp [x, z]
    have hyz : y ≠ z := by simp [y, z]
    let w := (NeWord.singleton (M := M) (u x) (factorGen_ne_one (hne x))).append hxy
      (NeWord.singleton (M := M) (u y) (factorGen_ne_one (hne y)))
    refine ⟨w.prod, of (M := M) (u z) * w.prod * (of (M := M) (u z))⁻¹, ?_⟩
    have := not_commute_neWord_conj (w.append hxy.symm w) (G := M) hxz hyz (b := u z)
      (factorGen_ne_one (hne z))
    rw [NeWord.append_prod] at this
    convert this using 2
    group

end LowDimensionalTopology.SeifertBordered
