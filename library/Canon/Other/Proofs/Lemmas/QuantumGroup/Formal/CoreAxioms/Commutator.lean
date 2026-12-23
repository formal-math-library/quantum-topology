import Canon.Other.Proofs.Lemmas.QuantumGroup.Formal.CoreAxioms.CommutatorTwoLegs

/-!
# Commutators of beads lie in the core

The commutator of any two beads lies in the tensor power of the core subalgebra once that of two
beads seen from the one leg that they share does, the beads normalise the core and merging
preserves it.

## Main statements

* `Canon.FormalQuantumGroup.commutator_legBead_mem`: the commutator of two beads.
-/

open PowerSeries

noncomputable section

namespace Canon.FormalQuantumGroup

variable {I : Type*} [Fintype I] [DecidableEq I] {k : Type*} [CommRing k] [Algebra ℚ k]
  {D : CartanDatum I} {d : I → kˣ} {w : List I} (h : IsStandardData D d w) {N : ℕ}

/-- A bead that is not diagonal is a bead seen from either of its legs. -/
theorem exists_bead₁_eq {p a : Fin N × Fin N} (hp : a.1 = p.1 ∧ a.2 = p.2 ∨ a.1 = p.2 ∧ a.2 = p.1) :
    legBead h p.1 p.2 = bead₁ h a.1 a.2 true ∨
      legBead h p.1 p.2 = (bead₁ h a.1 a.2 false)⁻¹ := by
  rcases hp with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
  · exact Or.inl (by simp [bead₁, h₁, h₂])
  · exact Or.inr (by simp [bead₁, h₁, h₂])

variable (h1 : (1 : RootPower D.a d 1) ∈ coreTensorPower D d w h 1)
  (hmul : ∀ x ∈ coreTensorPower D d w h 1, ∀ y ∈ coreTensorPower D d w h 1,
    x * y ∈ coreTensorPower D d w h 1)
  (hconj : ∀ (n : ℕ) (a b : Fin n), ∀ x ∈ coreTensorPower D d w h n,
    (legBead h a b : RootPower D.a d n) * x * ↑(legBead h a b)⁻¹ ∈ coreTensorPower D d w h n ∧
      (↑(legBead h a b)⁻¹ : RootPower D.a d n) * x * legBead h a b ∈ coreTensorPower D d w h n)
  (hmerge : ∀ {a b : Fin 4}, a ≠ b → ∀ x ∈ coreTensorPower D d w h 4,
    rootMerge D.a d a b x ∈ coreTensorPower D d w h 4)
  (hthree : ∀ e e' : Bool, ((bead₁ h 0 1 e * bead₁ h 0 2 e' * (bead₁ h 0 1 e)⁻¹ *
    (bead₁ h 0 2 e')⁻¹ : (RootPower D.a d 3)ˣ) : RootPower D.a d 3) ∈ coreTensorPower D d w h 3)
  (hcentral : ∀ (n : ℕ) (a : Fin n) (x : RootPower D.a d n),
    Commute (legBead h a a : RootPower D.a d n) x)

include h1 hmul hconj hmerge hthree in
/-- Two beads seen from a common leg have their commutator in the core. -/
theorem commutator_bead₁_mem_of_fst {a b c : Fin N} (hab : a ≠ b) (hac : a ≠ c) (e e' : Bool) :
    ((bead₁ h a b e * bead₁ h a c e' * (bead₁ h a b e)⁻¹ * (bead₁ h a c e')⁻¹ :
      (RootPower D.a d N)ˣ) : RootPower D.a d N) ∈ coreTensorPower D d w h N := by
  by_cases hbc : b = c
  · subst hbc
    have := h.rootPlace_mem h1 hmul (pairLeg hab)
      (commutator_bead₁_mem h h1 hmul hconj hmerge hthree e e')
    have e₀ : ∀ v : (RootPower D.a d 2)ˣ, rootPlace D.a d (pairLeg hab) (v : RootPower D.a d 2) =
        (Units.map (rootPlace D.a d (pairLeg hab)).toMonoidHom v : (RootPower D.a d N)ˣ) :=
      fun _ ↦ rfl
    rw [e₀, map_mul, map_mul, map_mul, map_inv, map_inv, map_rootPlace_bead₁,
      map_rootPlace_bead₁, pairLeg_zero, pairLeg_one] at this
    exact this
  · exact commutator_bead₁_mem_of_ne h h1 hmul hthree hab hac hbc e e'

include h1 hmul hconj hmerge hthree hcentral in
/-- The commutator of two beads lies in the tensor power of the core subalgebra. -/
theorem commutator_legBead_mem (p q : Fin N × Fin N) :
    ((legBead h p.1 p.2 * legBead h q.1 q.2 * (legBead h p.1 p.2)⁻¹ * (legBead h q.1 q.2)⁻¹ :
      (RootPower D.a d N)ˣ) : RootPower D.a d N) ∈ coreTensorPower D d w h N := by
  have hcomm : Commute (legBead h p.1 p.2) (legBead h q.1 q.2) →
      ((legBead h p.1 p.2 * legBead h q.1 q.2 * (legBead h p.1 p.2)⁻¹ * (legBead h q.1 q.2)⁻¹ :
        (RootPower D.a d N)ˣ) : RootPower D.a d N) ∈ coreTensorPower D d w h N := fun hc ↦ by
    rw [hc.eq, mul_inv_cancel_right, mul_inv_cancel]
    exact h.one_mem_coreTensorPower h1
  by_cases hp : p.1 = p.2
  · exact hcomm (Units.ext (hp ▸ (hcentral N p.1 _).eq))
  by_cases hq : q.1 = q.2
  · exact hcomm (Units.ext (hq ▸ (hcentral N q.1 _).eq.symm))
  by_cases hd : Disjoint ({p.1, p.2} : Finset (Fin N)) {q.1, q.2}
  · exact hcomm (Units.ext (commute_of_mem_legSupp hd (legBead_mem h _ _).1
      (legBead_mem h _ _).1).eq)
  obtain ⟨a, hap, haq⟩ := Finset.not_disjoint_iff.1 hd
  obtain ⟨b, hab, hb⟩ : ∃ b, a ≠ b ∧
      ((a, b).1 = p.1 ∧ (a, b).2 = p.2 ∨ (a, b).1 = p.2 ∧ (a, b).2 = p.1) := by
    rcases Finset.mem_insert.1 hap with rfl | hap
    · exact ⟨p.2, hp, Or.inl ⟨rfl, rfl⟩⟩
    · rw [Finset.mem_singleton] at hap
      exact ⟨p.1, hap ▸ Ne.symm hp, Or.inr ⟨hap, rfl⟩⟩
  obtain ⟨c, hac, hc⟩ : ∃ c, a ≠ c ∧
      ((a, c).1 = q.1 ∧ (a, c).2 = q.2 ∨ (a, c).1 = q.2 ∧ (a, c).2 = q.1) := by
    rcases Finset.mem_insert.1 haq with rfl | haq
    · exact ⟨q.2, hq, Or.inl ⟨rfl, rfl⟩⟩
    · rw [Finset.mem_singleton] at haq
      exact ⟨q.1, haq ▸ Ne.symm hq, Or.inr ⟨haq, rfl⟩⟩
  have key := @commutator_bead₁_mem_of_fst I _ _ k _ _ D d w h N h1 hmul hconj hmerge hthree a
  have hconj' := @conj_bead₁_mem I _ _ k _ _ D d w h N hconj
  rcases exists_bead₁_eq h hb with ep | ep <;> rcases exists_bead₁_eq h hc with eq | eq <;>
    rw [ep, eq]
  · exact key hab hac true true
  · simpa [mul_assoc] using (hconj' a c false (key hac hab false true)).2
  · simpa [mul_assoc] using (hconj' a b false (key hac hab true false)).2
  · simpa [mul_assoc] using
      (hconj' a b false (hconj' a c false (key hab hac false false)).2).2

end Canon.FormalQuantumGroup

end
