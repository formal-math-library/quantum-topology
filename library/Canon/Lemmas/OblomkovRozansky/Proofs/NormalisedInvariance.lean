/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.PLMarkov.ClosedBraidWords
import Canon.Lemmas.StatementNotions.OblomkovRozansky.Markov.KinkHomology
import Canon.OblomkovRozansky.Proofs.BraidHomologyConj

/-!
# The normalised homology of a braid depends only on its closure

For a braid of writhe `w` on `n` strands, the vectors of weight `q^i t^j` in the normalised space
`𝓗^k` are a piece of `braidHypercohomology` in the exterior degree `m` with `2 m = k - w + n - 1`,
and its degree is `q^(n² - i) t^(m + w - j)`.  A kink on a new last strand moves these numbers in
the same way as the homology, so that `𝓗^k` does not change.

## Main results

* `FurtherTheory.exists_normalisedBraidHomology_equiv`: Markov equivalent braids.
* `FurtherTheory.exists_normalisedBraidHomology_equiv_of_closures`: braids with isotopic closures.
-/

noncomputable section

open Braid CategoryTheory MatrixFactorization OblomkovRozansky
open scoped Manifold

namespace FurtherTheory

section Parts

variable {n : ℕ} {β : BraidGroup n} {k w : ℤ}

/-- The vectors of a weight in the normalised homology are a piece of `braidHypercohomology`. -/
theorem nonempty_normalised_piece (hw : Multiplicative.toAdd (BraidGroup.exponentSum n β) = w)
    {m : ℕ} (hk : k - w + n - 1 = 2 * m) {i j a b : ℤ} (ε : ZMod 2) (ha : (n : ℤ) ^ 2 - i = a)
    (hb : m + w - j = b) :
    Nonempty (normalisedBraidHomology β k i j ε ≃ₗ[ℂ] braidHypercohomology β m a b ε) := by
  have h : normalisedBraidHomology β k i j ε =
      weightRep i j (unshiftedHypercohomology β m ε (i - (-w + n), j - 0)) := by
    subst hw
    unfold normalisedBraidHomology
    dsimp only
    rw [if_pos ⟨⟨m, by omega⟩, by omega⟩, show
      ((k - Multiplicative.toAdd (BraidGroup.exponentSum n β) + n - 1) / 2).toNat = m by omega]
    rfl
  have hp := FurtherNotions.OblomkovRozansky.nonempty_weight_equiv β m ε (i - (-w + n)) (j - 0)
  dsimp only at hp
  rw [hw, show (n : ℤ) * (n - 1) + w - (i - (-w + n)) = a by rw [← ha]; ring,
    show (m : ℤ) + w - (j - 0) = b by rw [← hb, sub_zero]] at hp
  rw [h]
  exact hp

/-- In the other indices there are no vectors. -/
theorem subsingleton_normalised_piece
    (hw : Multiplicative.toAdd (BraidGroup.exponentSum n β) = w)
    (hk : ∀ m : ℕ, k - w + n - 1 ≠ 2 * m) (i j : ℤ) (ε : ZMod 2) :
    Subsingleton (normalisedBraidHomology β k i j ε) := by
  subst hw
  unfold normalisedBraidHomology
  dsimp only
  rw [if_neg]
  · exact inferInstanceAs (Subsingleton PUnit)
  · rintro ⟨⟨r, hr⟩, h₀⟩
    exact hk r.toNat (by omega)

end Parts

/-- The homology of a braid with a kink on a new last strand. -/
theorem nonempty_kink_hypercohomology {m : ℕ} (β : BraidGroup (m + 1)) (k : ℕ) (q t : ℤ)
    (ε : ZMod 2) :
    let γ := BraidGroup.inclSucc (m + 1) β
    let σ : BraidGroup (m + 1 + 1) := BraidGroup.σ (n := m + 1 + 1) (Fin.last m)
    Nonempty (braidHypercohomology (γ * σ) k (q + (2 * m + 3)) (t + 1) ε ≃ₗ[ℂ]
      braidHypercohomology β k q t ε) ∧
    Nonempty (braidHypercohomology (γ * σ⁻¹) (k + 1) (q + (2 * m + 3)) t (ε + 1) ≃ₗ[ℂ]
      braidHypercohomology β k q t ε) ∧
    Subsingleton (braidHypercohomology (γ * σ⁻¹) 0 q t ε) := by
  intro γ σ
  obtain ⟨v, rfl⟩ := exists_braidWord β
  have hU := isUnitFactorization_unitMatrixFactorization
  have hP := fun n => isPositiveCrossing_positiveCrossingFactorization (n := n)
  have hN := fun n => isNegativeCrossing_negativeCrossingFactorization (n := n)
  let v' (s : Bool) : List (Fin (m + 1 + 1 - 1) × Bool) :=
    v.map (fun a => (⟨a.1, by omega⟩, a.2)) ++ [(Fin.last m, s)]
  have hp : γ * σ = BraidGroup.mk (m + 1 + 1) (FreeGroup.mk (v' true)) := by
    rw [← FreeGroup.mul_mk, map_mul, ← BraidGroup.inclSucc_mk_mk]
    rfl
  have hn : γ * σ⁻¹ = BraidGroup.mk (m + 1 + 1) (FreeGroup.mk (v' false)) := by
    rw [← FreeGroup.mul_mk, map_mul, ← BraidGroup.inclSucc_mk_mk]
    rfl
  obtain ⟨b⟩ := nonempty_braidHypercohomology_mk v k q t ε
  rw [hp, hn]
  refine ⟨?_, ?_, ?_⟩
  · obtain ⟨a⟩ := nonempty_braidHypercohomology_mk (v' true) k (q + (2 * m + 3)) (t + 1) ε
    obtain ⟨c⟩ := Markov.homology_positiveKink (hU _) (hP _) (hN _) (hU _) (hP _) (hN _) v k q t ε
    rw [add_zero, add_zero] at c
    exact ⟨(a.trans c).trans b.symm⟩
  · obtain ⟨a⟩ := nonempty_braidHypercohomology_mk (v' false) (k + 1) (q + (2 * m + 3)) t (ε + 1)
    obtain ⟨c⟩ := (Markov.homology_negativeKink (hU _) (hP _) (hN _) (hU _) (hP _) (hN _) v).1
      k q t ε
    rw [add_zero] at c
    exact ⟨(a.trans c).trans b.symm⟩
  · obtain ⟨a⟩ := nonempty_braidHypercohomology_mk (v' false) 0 q t ε
    exact @Equiv.subsingleton _ _ a.toEquiv ((Markov.homology_negativeKink (hU _) (hP _) (hN _)
      (hU _) (hP _) (hN _) v).2 0 zero_lt_one q t ε)

/-- A positive kink on a new last strand does not change the normalised homology. -/
theorem nonempty_normalised_mul_σ {m : ℕ} (β : BraidGroup (m + 1)) (k i j : ℤ) (ε : ZMod 2) :
    Nonempty (normalisedBraidHomology
        (BraidGroup.inclSucc (m + 1) β * BraidGroup.σ (n := m + 1 + 1) (Fin.last m)) k i j ε ≃ₗ[ℂ]
      normalisedBraidHomology β k i j ε) := by
  have hw := BraidGroup.toAdd_exponentSum_inclSucc_mul_σ m β
  generalize hβ : Multiplicative.toAdd (BraidGroup.exponentSum (m + 1) β) = w at hw
  by_cases h : ∃ r : ℕ, k - w + (m + 1 : ℕ) - 1 = 2 * r
  · obtain ⟨r, hr⟩ := h
    obtain ⟨c⟩ := (nonempty_kink_hypercohomology β r (((m + 1 : ℕ) : ℤ) ^ 2 - i) (r + w - j) ε).1
    obtain ⟨a⟩ := nonempty_normalised_piece hβ hr (i := i) (j := j) ε rfl rfl
    obtain ⟨b⟩ := nonempty_normalised_piece hw (m := r) (k := k) (i := i) (j := j)
      (a := ((m + 1 : ℕ) : ℤ) ^ 2 - i + (2 * m + 3)) (b := r + w - j + 1)
      (by push_cast at hr ⊢; omega) ε (by push_cast; ring) (by ring)
    exact ⟨(b.trans c).trans a.symm⟩
  · push Not at h
    have h₁ := subsingleton_normalised_piece hβ h i j ε
    have h₂ := subsingleton_normalised_piece (k := k) hw
      (fun r hr => h r (by push_cast at hr ⊢; omega)) i j ε
    exact ⟨LinearEquiv.ofSubsingleton _ _⟩

/-- A negative kink on a new last strand changes only the parity. -/
theorem nonempty_normalised_mul_σ_inv {m : ℕ} (β : BraidGroup (m + 1)) (k i j : ℤ) (ε : ZMod 2) :
    Nonempty (normalisedBraidHomology
        (BraidGroup.inclSucc (m + 1) β * (BraidGroup.σ (n := m + 1 + 1) (Fin.last m))⁻¹) k i j
          (ε + 1) ≃ₗ[ℂ]
      normalisedBraidHomology β k i j ε) := by
  have hw := BraidGroup.toAdd_exponentSum_inclSucc_mul_σ_inv m β
  generalize hβ : Multiplicative.toAdd (BraidGroup.exponentSum (m + 1) β) = w at hw
  by_cases h : ∃ r : ℕ, k - w + (m + 1 : ℕ) - 1 = 2 * r
  · obtain ⟨r, hr⟩ := h
    obtain ⟨c⟩ := (nonempty_kink_hypercohomology β r (((m + 1 : ℕ) : ℤ) ^ 2 - i)
      (r + w - j) ε).2.1
    obtain ⟨a⟩ := nonempty_normalised_piece hβ hr (i := i) (j := j) ε rfl rfl
    obtain ⟨b⟩ := nonempty_normalised_piece hw (m := r + 1) (k := k) (i := i) (j := j)
      (a := ((m + 1 : ℕ) : ℤ) ^ 2 - i + (2 * m + 3)) (b := r + w - j)
      (by push_cast at hr ⊢; omega) (ε + 1) (by push_cast; ring) (by push_cast; ring)
    exact ⟨(b.trans c).trans a.symm⟩
  · push Not at h
    have h₁ := subsingleton_normalised_piece hβ h i j ε
    have h₂ : Subsingleton (normalisedBraidHomology (BraidGroup.inclSucc (m + 1) β *
        (BraidGroup.σ (n := m + 1 + 1) (Fin.last m))⁻¹) k i j (ε + 1)) := by
      by_cases h0 : k - w + (m + 1 : ℕ) - 1 = -2
      · obtain ⟨b⟩ := nonempty_normalised_piece hw (m := 0) (k := k) (i := i) (j := j)
          (by push_cast at h0 ⊢; omega) (ε + 1) rfl rfl
        exact @Equiv.subsingleton _ _ b.toEquiv
          (nonempty_kink_hypercohomology β 0 _ _ (ε + 1)).2.2
      · refine subsingleton_normalised_piece (k := k) hw (fun r hr => ?_) i j (ε + 1)
        rcases r with _ | r
        · exact h0 (by push_cast at hr ⊢; omega)
        · exact h r (by push_cast at hr ⊢; omega)
    exact ⟨LinearEquiv.ofSubsingleton _ _⟩

/-- A linear isomorphism between parts of one weight respects the torus. -/
theorem nonempty_repEquiv_of_linearEquiv {n n' : ℕ} {β : BraidGroup n} {β' : BraidGroup n'}
    {k i j : ℤ} {ε ε' : ZMod 2} (f : normalisedBraidHomology β k i j ε ≃ₗ[ℂ]
      normalisedBraidHomology β' k i j ε') :
    Nonempty ((normalisedBraidHomology β k i j ε).ρ.Equiv
      (normalisedBraidHomology β' k i j ε').ρ) :=
  ⟨.mk f fun g => LinearMap.ext fun v => f.toLinearMap.map_smul_of_tower (g.1 ^ i * g.2 ^ j) v⟩

/-- **Markov equivalent braids** have the same normalised homology: for all `k` the vectors of a
weight `q^i t^j` in `𝓗^k` are isomorphic representations of the torus, with the parity moved by
a constant. -/
theorem exists_normalisedBraidHomology_equiv {n n' : ℕ} {β : BraidGroup n} {β' : BraidGroup n'}
    (h : MarkovEquiv ⟨n, β⟩ ⟨n', β'⟩) :
    ∃ δ : ZMod 2, ∀ (k i j : ℤ) (ε : ZMod 2),
      Nonempty ((normalisedBraidHomology β k i j (ε + δ)).ρ.Equiv
        (normalisedBraidHomology β' k i j ε).ρ) := by
  let R : (Σ n, BraidGroup n) → (Σ n, BraidGroup n) → Prop := fun x y =>
    ∃ δ : ZMod 2, ∀ (k i j : ℤ) (ε ε' : ZMod 2), ε' = ε + δ →
      Nonempty (normalisedBraidHomology x.2 k i j ε' ≃ₗ[ℂ] normalisedBraidHomology y.2 k i j ε)
  have symm {x y} : R x y → R y x := fun ⟨δ, hδ⟩ => ⟨δ, fun k i j ε ε' hε =>
    (hδ k i j ε' ε (by rw [hε, add_assoc, ZModModule.add_self, add_zero])).map .symm⟩
  have trans {x y z} : R x y → R y z → R x z := fun ⟨δ, hδ⟩ ⟨δ', hδ'⟩ =>
    ⟨δ' + δ, fun k i j ε ε' hε => (hδ k i j (ε + δ') ε' (by rw [hε, add_assoc])).elim
      fun f => (hδ' k i j ε _ rfl).map f.trans⟩
  have stab {x y} (hy : IsStabilisation x y) : R y x := by
    obtain ⟨_ | m, γ⟩ := x
    · exact absurd hy.fst_pos (lt_irrefl 0)
    obtain rfl | rfl := (isStabilisation_succ_iff γ y).1 hy
    · refine ⟨0, fun k i j ε ε' hε => ?_⟩
      rw [hε, add_zero]
      exact nonempty_normalised_mul_σ γ k i j ε
    · refine ⟨1, fun k i j ε ε' hε => ?_⟩
      rw [hε]
      exact nonempty_normalised_mul_σ_inv γ k i j ε
  have main {x y} (h : MarkovEquiv x y) : R x y := by
    induction h with
    | rel x y h =>
      obtain ⟨α, rfl⟩ | h | h := h
      · refine ⟨0, fun k i j ε ε' hε => ?_⟩
        rw [hε, add_zero]
        have := (braidHomology_conj_proved x.1 x.2 α⁻¹).2.2.2 k i j ε
        rwa [inv_inv] at this
      · exact symm (stab h)
      · exact stab h
    | refl x => exact ⟨0, fun k i j ε ε' hε => by rw [hε, add_zero]; exact ⟨.refl ℂ _⟩⟩
    | symm x y _ ih => exact symm ih
    | trans x y z _ _ ih ih' => exact trans ih ih'
  obtain ⟨δ, hδ⟩ := main h
  exact ⟨δ, fun k i j ε => nonempty_repEquiv_of_linearEquiv (hδ k i j ε _ rfl).some⟩

/-- **The normalised homology is an invariant of the closure.**  If the closures of two braids are
isotopic links, then for all `k` the vectors of a weight `q^i t^j` in `𝓗^k` are isomorphic
representations of the torus for the two braids, with the parity moved by a constant. -/
theorem exists_normalisedBraidHomology_equiv_of_closures {n n' l : ℕ} {β : BraidGroup n}
    {β' : BraidGroup n'}
    {L L' : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) l}
    (hL : IsClosure β L) (hL' : IsClosure β' L') (h : L.Equivalent L') :
    ∃ δ : ZMod 2, ∀ (k i j : ℤ) (ε : ZMod 2),
      Nonempty ((normalisedBraidHomology β k i j (ε + δ)).ρ.Equiv
        (normalisedBraidHomology β' k i j ε).ρ) := by
  refine exists_normalisedBraidHomology_equiv ?_
  rcases n with _ | n
  · rcases n' with _ | n'
    · have := BraidGroup.subsingleton_of_le_one zero_le_one
      exact Subsingleton.elim β β' ▸ .refl _
    · exact (markovEquiv_of_equivalent_closures_of_one_le n'.succ_pos hL' hL h.symm).symm
  · exact markovEquiv_of_equivalent_closures_of_one_le n.succ_pos hL hL' h

end FurtherTheory

end
