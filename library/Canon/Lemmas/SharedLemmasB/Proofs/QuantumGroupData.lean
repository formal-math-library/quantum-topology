import Canon.Bridge.Proofs.QuantumGroup.LevelAlcove
import Canon.Bridge.Proofs.QuantumGroup.QNumber
import Canon.Lemmas.QuantumGroup.UqAtEquiv
import Canon.Lemmas.RootSystem.Highest

/-!
# The form, the Serre elements and the alcove of a Cartan datum

The library has a second structure of Cartan data, `Canon.CartanDatum`, inside its proofs. Here
three notions over the two structures are compared.

## Main results

* `SharedLemmasB.eq_form_toOther_iff`: the pairing of a datum is the Gram matrix of the form on the
  root lattice, and determines it.
* `SharedLemmasB.quantumSerre_toOther`: the quantum Serre elements agree.
* `SharedLemmasB.fundamentalAlcove_toOther_eq_alcove`: the alcoves of a simple datum agree at every
  order of the parameter.
-/

open Finsupp QuantumGroup

namespace SharedLemmasB

variable {I : Type*} (C : CartanDatum I)

/-- **The symmetric pairing.** The form on the root lattice is the only bilinear form whose values
on simple roots are the numbers `i · j`. -/
theorem eq_form_toOther_iff (B : (I →₀ ℤ) →ₗ[ℤ] (I →₀ ℤ) →ₗ[ℤ] ℤ) :
    B = C.toOther.form ↔ ∀ i j, B (single i 1) (single j 1) = C.pairing i j := by
  have h : ∀ i j, C.toOther.form (single i 1) (single j 1) = C.pairing i j := fun i j => by
    simp [Canon.CartanDatum.form, Canon.CartanDatum.dot, CartanDatum.pairing]
  refine ⟨fun e i j => e ▸ h i j, fun e => ?_⟩
  ext i j
  simpa [h] using e i j

/-- **The quantum Serre elements.** The left sides of the quantum Serre relations agree. -/
theorem quantumSerre_toOther {k A : Type*} [CommRing k] [Ring A] [Algebra k A] (q : kˣ)
    (x : I → A) (i j : I) :
    C.toOther.quantumSerre q x i j = serreSum (q ^ C.d i) (C.cartan i j) (x i) (x j) := by
  simp only [Canon.CartanDatum.quantumSerre, serreSum, otherQBinom_eq,
    Uq.balancedBinomial_natCast, CartanDatum.toOther_a, CartanDatum.toOther_d]

variable [Fintype I] {C}

/-- The highest short root is the highest short root of the other structure. -/
theorem isHighestShortRoot_toOther (hC : C.IsSimple) :
    C.toOther.IsHighestShortRoot (equivFunOnFinite.symm C.highestShortRoot) := by
  classical
  have hg := hC.1.isGreatest_highestShortRoot hC.2.1
  obtain ⟨i, hi⟩ := hC.2.2
  have hs : Pi.single i 1 ∈ C.shortRoots := ⟨C.single_mem_roots i, fun γ hγ => by
    obtain ⟨j, hj⟩ := C.exists_rootNorm_eq_of_mem_roots hγ
    rw [C.rootNorm_single, hj, hi]
    have := C.d_pos j
    omega⟩
  have h0 : 0 ≤ C.highestShortRoot := (Pi.single_nonneg.2 zero_le_one).trans (hg.2 hs)
  refine ⟨⟨Or.inl (C.mem_positiveRoots_toOther.2 ⟨hg.1.1, h0⟩), fun γ hγ => ?_⟩, fun γ hγ => ?_⟩
  · rw [C.form_toOther_self, C.form_toOther_self]
    exact hg.1.2 _ (C.mem_positiveRoots_toOther.1 hγ).1
  · rcases hγ.1 with h | h
    · refine hg.2 ⟨(C.mem_positiveRoots_toOther.1 h).1, fun δ hδ => ?_⟩
      obtain ⟨j, hj⟩ := C.exists_rootNorm_eq_of_mem_roots hδ
      have := hγ.2 _ (C.toOther.single_one_mem_positiveRoots j)
      rwa [C.form_toOther_self, C.form_toOther_self, single_eq_pi_single, C.rootNorm_single,
        ← hj] at this
    · exact (neg_nonneg.1 h.2).trans h0

/-- **The fundamental alcove.** For a simple datum the two alcoves agree at every order `ℓ`. -/
theorem fundamentalAlcove_toOther_eq_alcove (hC : C.IsSimple) (ℓ : ℕ) :
    C.toOther.fundamentalAlcove ℓ = C.alcove ℓ := by
  have hφ := isHighestShortRoot_toOther hC
  have hθ := CartanDatum.isHighestRoot_toOther hC
  have hl := C.lacingNumber_toOther hC
  have key : ∀ (β : I → ℤ) (m : ℕ), β ∈ C.roots →
      (∀ θ, C.toOther.IsAlcoveWallRoot ℓ θ ↔ θ = equivFunOnFinite.symm β) →
      ℓ * C.rootNorm C.highestShortRoot = m * C.rootNorm β →
      C.toOther.fundamentalAlcove ℓ = C.alcoveOf β m := by
    intro β m hβ hw hm
    ext x
    have hb : C.corootPairing β (x + C.rho) < m ↔
        2 * C.toOther.weightPairing (x + C.rho) (equivFunOnFinite.symm β) <
          ℓ * C.rootNorm C.highestShortRoot := by
      rw [C.weightPairing_toOther, coe_equivFunOnFinite_symm, ← C.corootPairing_mul_rootNorm hβ,
        hm, mul_lt_mul_iff_left₀ (C.rootNorm_pos_of_mem_roots hβ)]
    have hd : (∀ i, 0 < (x + C.rho) i) ↔ C.IsDominant x :=
      forall_congr' fun i => by simp [CartanDatum.rho]
    rw [CartanDatum.alcoveOf, Canon.CartanDatum.fundamentalAlcove, Set.mem_ofPred_eq,
      Set.mem_ofPred_eq, C.weylVector_toOther, hd, hb]
    refine ⟨fun h => ⟨hC.1, hC.2.1, h.1, ?_⟩, fun h => ⟨h.2.2.1, fun φ θ hφ' hθ' => ?_⟩⟩
    · simpa [C.form_toOther_self] using h.2 _ _ hφ ((hw _).2 rfl)
    · obtain rfl := hφ'.unique hφ
      obtain rfl := (hw θ).1 hθ'
      simpa [C.form_toOther_self] using h.2.2.2
  rw [CartanDatum.alcove]
  split_ifs with h
  · refine key _ _ (hC.1.isGreatest_highestRoot hC.2.1).1 (fun θ => ?_) ?_
    · rw [Canon.CartanDatum.IsAlcoveWallRoot, if_pos (hl ▸ h)]
      exact ⟨fun hθ' => hθ.unique hθ' |>.symm, fun e => e ▸ hθ⟩
    · obtain ⟨m, rfl⟩ := h
      have hlen := (C.isSimple_toOther hC).form_highestRoot hθ hφ
      rw [C.form_toOther_self, C.form_toOther_self, hl] at hlen
      simp only [coe_equivFunOnFinite_symm] at hlen
      rw [Nat.mul_div_cancel_left _ hC.2.1.lacingNumber_pos, hlen]
      push_cast
      ring
  · refine key _ _ (hC.1.isGreatest_highestShortRoot hC.2.1).1.1 (fun θ => ?_) rfl
    rw [Canon.CartanDatum.IsAlcoveWallRoot, if_neg (hl ▸ h)]
    exact ⟨fun hθ' => hφ.unique hθ' |>.symm, fun e => e ▸ hφ⟩

end SharedLemmasB
