import Canon.Lemmas.MainEquivalence.DeepCoweights.Steps
import Canon.MainEquivalence.DegreeParts

/-!
# Deep sequences exist

The steps of `exists_deep_steps` are repeated for all degrees of the characters. Up to central
coweights and to multiples of a number in the degrees there are finitely many steps.
-/

namespace MainEquivalence

/-- **Deep sequences exist**, with finitely many types. -/
theorem exists_deepSequence {I : Type*} [Fintype I] {A : I → I → ℚ}
    (hC : ∀ i j, i ≠ j → A i j ≤ 0)
    (hA : ∀ v : I → ℚ, (∀ i, v i < 0 → 0 ≤ ∑ j, A i j * v j) → 0 ≤ v) (N : ℚ)
    (w : I → I → ℤ) (hw : ∀ l i, i ≠ l → ∑ j, A i j * w l j = 0)
    (hw' : ∀ l, 0 < ∑ j, A l j * w l j) (r : ℕ) {M : ℕ} (hM : 0 < M) :
    ∃ (q : DeepSequence A N r) (F : Finset ℕ), ∀ n ∈ q.S, ∃ m ∈ F, m ∈ q.S ∧ q.J n = q.J m ∧
      (∃ c : I → ℕ, (∀ j ∉ q.J n, c j = 0) ∧ q.θ n = q.θ m + ∑ j, c j • w j) ∧
      ∃ c : Fin r → ℤ, q.d n = q.d m + (M : ℤ) • c := by
  obtain ⟨S, θ, J, F, h₁, h₂, h₅, h₃, h₄⟩ := exists_deep_steps hC hA N w hw hw'
  let e : (Fin r → ℤ) → ℕ := Encodable.encode
  let d (n : ℕ) : Fin r → ℤ := (Encodable.decode n.unpair.1).getD 0
  have hd c m : d (Nat.pair (e c) m) = c := by simp [d, e]
  let q : DeepSequence A N r :=
    { S := {n | n.unpair.2 ∈ S ∧ e (d n) = n.unpair.1}
      θ := fun n ↦ θ n.unpair.2
      d := d
      J := fun n ↦ J n.unpair.2
      deep := fun m hm ↦ h₁ _ hm.1
      forall_not_le_iff := fun m hm t ht ↦ by
        refine Iff.trans ⟨fun h l hl hlm ↦ ?_, fun h l hl hlm hdl ↦ h _ hl.1 ?_⟩ (h₂ _ hm.1 t ht)
        · have := h (Nat.pair m.unpair.1 l) (by simpa [d, hl] using hm.2)
            ((Nat.pair_lt_pair_right _ hlm).trans_eq m.pair_unpair) (by simp [d])
          simpa using this
        · have h' : l.unpair.1 = m.unpair.1 := by rw [← hl.2, hdl, hm.2]
          by_contra! hle
          rw [← m.pair_unpair, ← l.pair_unpair, h'] at hlm
          exact hlm.not_ge (hle.eq_or_lt.elim (fun h ↦ h ▸ le_rfl)
            fun h ↦ (Nat.pair_lt_pair_right _ h).le)
      limit := N + ∑ i, |A i i|
      le_of_deep := fun m hm ↦ h₅ _ hm.1
      exists_le := fun t c ↦ by
        obtain ⟨m, hm, h⟩ := h₃ t
        exact ⟨Nat.pair (e c) m, by simp [hd, hm], hd c m, by simpa using h⟩ }
  refine ⟨q, ((Fintype.piFinset fun _ ↦ Finset.Ico 0 (M : ℤ)) ×ˢ F).image
    fun p ↦ Nat.pair (e p.1) p.2, fun n hn ↦ ?_⟩
  obtain ⟨m, hm, hmS, hJ, h⟩ := h₄ _ hn.1
  have hM' : (0 : ℤ) < M := by exact_mod_cast hM
  refine ⟨Nat.pair (e fun a ↦ d n a % M) m, Finset.mem_image.2 ⟨(_, m), ?_, rfl⟩,
    ⟨by simpa using hmS, by simp [hd]⟩, by simpa [q] using hJ, by simpa [q] using h,
    fun a ↦ d n a / M, ?_⟩
  · simp [hm, Int.emod_nonneg _ hM'.ne', Int.emod_lt_of_pos _ hM']
  · exact funext fun a ↦
      ((congrArg (· + _) (congrFun (hd ..) a)).trans (Int.emod_add_mul_ediv ..)).symm

end MainEquivalence
