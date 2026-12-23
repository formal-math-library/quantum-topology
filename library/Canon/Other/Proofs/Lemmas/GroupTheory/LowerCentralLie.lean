import Mathlib.GroupTheory.Nilpotent
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.Tactic.Group

/-!
# Commutators of the terms of the lower central series

The commutator carries the terms `i` and `j` of the lower central series to the term `i + j + 1`,
and modulo the next term it satisfies the Jacobi identity. The identity is stated in the form used
to straighten brackets: modulo a subgroup between two consecutive terms.
-/

namespace Canon

open scoped commutatorElement

variable {G : Type*} [Group G]

/-- A subgroup between two consecutive terms of the lower central series is normal. -/
theorem normal_of_between_lowerCentralSeries {K : Subgroup G} {n : ℕ}
    (h₁ : Subgroup.lowerCentralSeries ⊤ (n + 1) ≤ K)
    (h₂ : K ≤ Subgroup.lowerCentralSeries ⊤ n) : K.Normal := by
  refine Subgroup.commutator_top_right_le_iff.1 (le_trans ?_ h₁)
  rw [Subgroup.lowerCentralSeries_succ]
  exact Subgroup.commutator_mono h₂ le_rfl

/-- The commutator of the terms `i` and `j` lies in the term `i + j + 1`. -/
theorem commutator_lowerCentralSeries_le (i j : ℕ) :
    ⁅Subgroup.lowerCentralSeries (⊤ : Subgroup G) i,
        Subgroup.lowerCentralSeries (⊤ : Subgroup G) j⁆ ≤
      Subgroup.lowerCentralSeries ⊤ (i + j + 1) := by
  induction j generalizing i with
  | zero => rw [add_zero, Subgroup.lowerCentralSeries_succ, Subgroup.lowerCentralSeries_zero]
  | succ j ih =>
    set N := Subgroup.lowerCentralSeries (⊤ : Subgroup G) (i + (j + 1) + 1) with hN
    have h₁ : ⁅⁅(⊤ : Subgroup G), Subgroup.lowerCentralSeries (⊤ : Subgroup G) i⁆,
        Subgroup.lowerCentralSeries (⊤ : Subgroup G) j⁆ ≤ N := by
      rw [Subgroup.commutator_comm ⊤, ← Subgroup.lowerCentralSeries_succ, hN,
        show i + (j + 1) + 1 = i + 1 + j + 1 by omega]
      exact ih (i + 1)
    have h₂ : ⁅⁅Subgroup.lowerCentralSeries (⊤ : Subgroup G) i,
        Subgroup.lowerCentralSeries (⊤ : Subgroup G) j⁆, (⊤ : Subgroup G)⁆ ≤ N := by
      rw [hN, show i + (j + 1) + 1 = i + j + 1 + 1 by omega,
        Subgroup.lowerCentralSeries_succ ⊤ (i + j + 1)]
      exact Subgroup.commutator_mono (ih i) le_rfl
    rw [Subgroup.lowerCentralSeries_succ, Subgroup.commutator_comm]
    set f := QuotientGroup.mk' N
    have key : ∀ {A B C : Subgroup G}, ⁅⁅A, B⁆, C⁆ ≤ N ↔
        ⁅⁅A.map f, B.map f⁆, C.map f⁆ = ⊥ := fun {A B C} => by
      rw [← Subgroup.map_commutator, ← Subgroup.map_commutator, Subgroup.map_eq_bot_iff,
        QuotientGroup.ker_mk']
    rw [key] at h₁ h₂ ⊢
    exact Subgroup.commutator_commutator_eq_bot_of_rotate h₁ h₂

/-- The commutator of elements of the terms `i` and `j` lies in each term up to `i + j + 1`. -/
theorem commutator_mem_lowerCentralSeries {i j k : ℕ} {a b : G}
    (ha : a ∈ Subgroup.lowerCentralSeries ⊤ i) (hb : b ∈ Subgroup.lowerCentralSeries ⊤ j)
    (h : k ≤ i + j + 1) :
    ⁅a, b⁆ ∈ Subgroup.lowerCentralSeries (⊤ : Subgroup G) k :=
  Subgroup.lowerCentralSeries_antitone ⊤ h
    (commutator_lowerCentralSeries_le i j (Subgroup.commutator_mem_commutator ha hb))

/-- An element whose commutators with a set and with a subgroup lie in a normal subgroup has
all its commutators with the subgroup they generate there. -/
theorem commutator_mem_of_mem_closure_sup {K T : Subgroup G} [K.Normal] {S : Set G} {a c : G}
    (hS : ∀ s ∈ S, ⁅a, s⁆ ∈ K) (hT : ∀ t ∈ T, ⁅a, t⁆ ∈ K)
    (hc : c ∈ Subgroup.closure S ⊔ T) : ⁅a, c⁆ ∈ K := by
  let Z := (Subgroup.centralizer {QuotientGroup.mk' K a}).comap (QuotientGroup.mk' K)
  have hZ : ∀ x, x ∈ Z ↔ ⁅a, x⁆ ∈ K := fun x => by
    rw [← QuotientGroup.eq_one_iff (N := K), ← QuotientGroup.mk'_apply, map_commutatorElement,
      commutatorElement_eq_one_iff_mul_comm, Subgroup.mem_comap,
      Subgroup.mem_centralizer_singleton_iff]
    exact eq_comm
  exact (hZ c).1 ((sup_le ((Subgroup.closure_le Z).2 fun s hs => (hZ s).2 (hS s hs))
    fun t ht => (hZ t).2 (hT t ht)) hc)

/-- The Jacobi identity modulo a normal subgroup containing the term after the weight of a triple
commutator: it contains `⁅⁅a, b⁆, c⁆` with `⁅a, ⁅b, c⁆⁆` and `⁅⁅a, c⁆, b⁆`. -/
theorem commutator_jacobi {i j l : ℕ} {a b c : G} {K : Subgroup G} [K.Normal]
    (ha : a ∈ Subgroup.lowerCentralSeries ⊤ i) (hb : b ∈ Subgroup.lowerCentralSeries ⊤ j)
    (hc : c ∈ Subgroup.lowerCentralSeries ⊤ l)
    (hK : Subgroup.lowerCentralSeries ⊤ (i + j + l + 3) ≤ K)
    (h₁ : ⁅a, ⁅b, c⁆⁆ ∈ K) (h₂ : ⁅⁅a, c⁆, b⁆ ∈ K) : ⁅⁅a, b⁆, c⁆ ∈ K := by
  have hd := commutator_mem_lowerCentralSeries hc hb le_rfl
  have he := commutator_mem_lowerCentralSeries hc ha le_rfl
  have hp := commutator_mem_lowerCentralSeries ha hb le_rfl
  have hpd : ⁅⁅a, b⁆, ⁅c, b⁆⁆ ∈ K := hK (commutator_mem_lowerCentralSeries hp hd (by omega))
  have hpe : ⁅⁅a, b⁆, ⁅c, a⁆⁆ ∈ K := hK (commutator_mem_lowerCentralSeries hp he (by omega))
  have hde : ⁅⁅c, b⁆, ⁅c, a⁆⁆ ∈ K := hK (commutator_mem_lowerCentralSeries hd he (by omega))
  simp only [← QuotientGroup.eq_one_iff, ← QuotientGroup.mk'_apply, map_commutatorElement,
    commutatorElement_eq_one_iff_commute] at h₁ h₂ hpd hpe hde ⊢
  set A := QuotientGroup.mk' K a
  set B := QuotientGroup.mk' K b
  set C := QuotientGroup.mk' K c
  set D := ⁅C, B⁆ with hD
  set E := ⁅C, A⁆ with hE
  set P := ⁅A, B⁆ with hP
  have hAD : Commute A D := by simpa [hD, commutatorElement_inv] using h₁.inv_right
  have hEB : Commute E B := by simpa [hE, commutatorElement_inv] using h₂.inv_left
  have key : C * P * C⁻¹ = P :=
    calc C * P * C⁻¹ = E * A * (D * B) * (E * A)⁻¹ * (D * B)⁻¹ := by
          simp only [hD, hE, hP, commutatorElement_def]; group
      _ = E * (A * D) * B * A⁻¹ * E⁻¹ * B⁻¹ * D⁻¹ := by group
      _ = E * (D * A) * B * A⁻¹ * E⁻¹ * B⁻¹ * D⁻¹ := by rw [hAD.eq]
      _ = E * D * P * (B * E⁻¹) * B⁻¹ * D⁻¹ := by simp only [hP, commutatorElement_def]; group
      _ = E * D * P * (E⁻¹ * B) * B⁻¹ * D⁻¹ := by rw [hEB.inv_left.eq]
      _ = E * ((D * P) * E⁻¹) * D⁻¹ := by group
      _ = E * (E⁻¹ * (D * P)) * D⁻¹ := by rw [(hde.mul_left hpe).inv_right.eq]
      _ = D * P * D⁻¹ := by group
      _ = P * D * D⁻¹ := by rw [hpd.eq]
      _ = P := by group
  exact (mul_inv_eq_iff_eq_mul.1 key).symm

end Canon
