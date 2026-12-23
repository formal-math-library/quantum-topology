import Canon.Lemmas.ClassicalLanglands.Picard.TwoChart.Curve
import Mathlib.LinearAlgebra.Matrix.Block

/-!
# Unipotent cocycles with the same entries next to the diagonal

A unipotent matrix of functions on the overlap of the charts of a curve glues a bundle with a flag
of lines.  If the classes of the entries next to the diagonal, times sections, give all classes
further up, the bundle depends on these entries only.

## Main results

* `MainEquivalence.exists_mem_eq_of_triangular`: triangular systems of equations.
* `MainEquivalence.exists_unipotent_of_superdiagonal`: isomorphisms of the bundles.
-/

noncomputable section

universe u

open Matrix TensorProduct
open ClassicalLanglands.Picard (TwoChartCurve)

namespace MainEquivalence

/-- **Triangular systems** of equations have solutions. -/
theorem exists_mem_eq_of_triangular {ι V A : Type*} [Finite ι] [AddCommGroup V] [AddCommGroup A]
    (K : AddSubgroup V) (F : V →+ ι → A) (r : ι → ℕ) (n₀ : ℕ)
    (hr : ∀ p q, n₀ ≤ r p → r p = r q → p = q)
    (hF : ∀ p, n₀ ≤ r p → ∀ y, ∃ v ∈ K, F v p = y ∧ ∀ q, r q < r p → F v q = 0) {f : ι → A}
    (hf : ∀ q, r q < n₀ → f q = 0) : ∃ v ∈ K, F v = f := by
  have key (n : ℕ) (hn : n₀ ≤ n) : ∃ v ∈ K, ∀ q, r q < n → F v q = f q := by
    induction n, hn using Nat.le_induction with
    | base => exact ⟨0, K.zero_mem, fun q hq => by rw [map_zero, hf q hq, Pi.zero_apply]⟩
    | succ n hn ih =>
      obtain ⟨v, hv, h⟩ := ih
      by_cases hp : ∃ p, r p = n
      · obtain ⟨p, rfl⟩ := hp
        obtain ⟨w, hw, h₁, h₂⟩ := hF p hn (f p - F v p)
        refine ⟨v + w, K.add_mem hv hw, fun q hq => ?_⟩
        rw [map_add, Pi.add_apply]
        rcases (Nat.lt_succ_iff.1 hq).lt_or_eq with hq | hq
        · rw [h q hq, h₂ q hq, add_zero]
        · rw [← hr p q hn hq.symm, h₁, add_sub_cancel]
      · exact ⟨v, hv, fun q hq => h q ((Nat.lt_succ_iff.1 hq).lt_of_ne fun e => hp ⟨q, e⟩)⟩
  obtain ⟨N, hN⟩ := (Set.finite_range r).bddAbove
  obtain ⟨v, hv, h⟩ := key (max n₀ (N + 1)) (le_max_left _ _)
  exact ⟨v, hv, funext fun q => h q (lt_max_of_lt_right (Nat.lt_succ_of_le (hN ⟨q, rfl⟩)))⟩

variable {k : Type u} [Field k] {C : TwoChartCurve k} {m : ℕ} {t : Fin (m + 1) → C.Aˣ}
  {e : Fin m → C.A} (he : ∀ (i : Fin (m + 1)) (l : Fin m), i < l.castSucc → ∀ h : C.A,
    ∃ (a a' : C.A₀) (b b' : C.A₁), C.i₀ a = (t i / t l.castSucc : C.Aˣ) * C.i₁ b ∧
      h = C.i₀ a * e l + C.i₀ a' + (t i / t l.succ : C.Aˣ) * C.i₁ b')
  {R : Type u} [CommRing R] [Algebra k R]

include he

/-- The classes that the entries next to the diagonal give, over a ring of parameters. -/
private theorem exists_section_mul_add {i : Fin (m + 1)} {l : Fin m} (hil : i < l.castSucc)
    (y : R ⊗[k] C.A) : ∃ (a a' : R ⊗[k] C.A₀) (b b' : R ⊗[k] C.A₁),
      C.res₀ R a * (1 ⊗ₜ (t l.castSucc : C.A)) = (1 ⊗ₜ (t i : C.A)) * C.res₁ R b ∧
        y = (C.res₀ R a * (1 ⊗ₜ e l) + C.res₀ R a') * (1 ⊗ₜ (t l.succ : C.A)) +
          (1 ⊗ₜ (t i : C.A)) * C.res₁ R b' := by
  induction y with
  | zero => exact ⟨0, 0, 0, 0, by simp, by simp⟩
  | add x y hx hy =>
    obtain ⟨a, a', b, b', h₁, h₂⟩ := hx
    obtain ⟨c, c', d, d', h₃, h₄⟩ := hy
    refine ⟨a + c, a' + c', b + d, b' + d', ?_, ?_⟩
    · simp only [map_add, add_mul, mul_add, h₁, h₃]
    · rw [h₂, h₄]
      simp only [map_add]
      ring
  | tmul x y =>
    obtain ⟨a, a', b, b', h₁, h₂⟩ := he i l hil (y * ↑(t l.succ)⁻¹)
    refine ⟨x ⊗ₜ a, x ⊗ₜ a', x ⊗ₜ b, x ⊗ₜ b', ?_, ?_⟩
    · simp only [Algebra.TensorProduct.map_tmul, AlgHom.id_apply,
        Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
      rw [h₁, div_eq_mul_inv, Units.val_mul, mul_right_comm, mul_assoc _ _ (t l.castSucc : C.A),
        Units.inv_mul, mul_one]
    · simp only [Algebra.TensorProduct.map_tmul, AlgHom.id_apply,
        Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul, ← tmul_add]
      rw [← mul_one y, ← Units.inv_mul (t l.succ), ← mul_assoc, h₂, div_eq_mul_inv, Units.val_mul]
      congr 1
      linear_combination (t i * C.i₁ b') * Units.inv_mul (t l.succ)

/-- **Unipotent cocycles** with the same entries next to the diagonal give isomorphic bundles. -/
theorem exists_unipotent_of_superdiagonal {N N' : Matrix (Fin (m + 1)) (Fin (m + 1)) (R ⊗[k] C.A)}
    (hN : ∀ i j, j ≤ i → N i j = (1 : Matrix _ _ _) i j)
    (hN' : ∀ i j, j ≤ i → N' i j = (1 : Matrix _ _ _) i j)
    (h : ∀ l : Fin m, N l.castSucc l.succ = 1 ⊗ₜ e l)
    (h' : ∀ l : Fin m, N' l.castSucc l.succ = 1 ⊗ₜ e l) :
    ∃ (P : Matrix (Fin (m + 1)) (Fin (m + 1)) (R ⊗[k] C.A₀))
      (Q : Matrix (Fin (m + 1)) (Fin (m + 1)) (R ⊗[k] C.A₁)),
      (∀ i j, j ≤ i → P i j = (1 : Matrix _ _ _) i j ∧ Q i j = (1 : Matrix _ _ _) i j) ∧
        P.map (C.res₀ R) * (N * diagonal fun i => 1 ⊗ₜ (t i : C.A)) =
          N' * (diagonal fun i => 1 ⊗ₜ (t i : C.A)) * Q.map (C.res₁ R) := by
  let D : Matrix (Fin (m + 1)) (Fin (m + 1)) (R ⊗[k] C.A) := diagonal fun i => 1 ⊗ₜ (t i : C.A)
  let K : AddSubgroup (Matrix (Fin (m + 1)) (Fin (m + 1)) (R ⊗[k] C.A₀) ×
      Matrix (Fin (m + 1)) (Fin (m + 1)) (R ⊗[k] C.A₁)) :=
    { carrier := {v | ∀ i j, j ≤ i → v.1 i j = 0 ∧ v.2 i j = 0}
      add_mem' := fun hv hw i j h => by simp [hv i j h, hw i j h]
      zero_mem' := fun i j h => ⟨rfl, rfl⟩
      neg_mem' := fun hv i j h => by simp [hv i j h] }
  let F : (Matrix (Fin (m + 1)) (Fin (m + 1)) (R ⊗[k] C.A₀) ×
      Matrix (Fin (m + 1)) (Fin (m + 1)) (R ⊗[k] C.A₁)) →+
        Fin (m + 1) × Fin (m + 1) → R ⊗[k] C.A :=
    AddMonoidHom.mk' (fun v p => ((C.res₀ R).mapMatrix v.1 * (N * D) -
      N' * D * (C.res₁ R).mapMatrix v.2) p.1 p.2) fun v w => by
        funext p
        simp only [Prod.fst_add, Prod.snd_add, map_add, Matrix.add_mul, Matrix.mul_add,
          add_sub_add_comm, Matrix.add_apply, Pi.add_apply]
  -- the entries, ordered by their distance to the diagonal and then from below
  have hd {d a d' a' : ℕ} (ha' : a' < m + 1) (h : d * (m + 1) + a ≤ d' * (m + 1) + a') :
      d ≤ d' := by
    by_contra! hdd
    have := Nat.mul_le_mul_right (m + 1) (Nat.succ_le_of_lt hdd)
    rw [Nat.succ_mul] at this
    omega
  have hlt (i : Fin (m + 1)) : m - i.1 < m + 1 := by omega
  obtain ⟨v, hv, h₁⟩ : ∃ v ∈ K, F v = - F (1, 1) := by
    refine exists_mem_eq_of_triangular K F (fun p => (p.2.1 - p.1.1) * (m + 1) + (m - p.1.1))
      (2 * (m + 1)) ?_ ?_ ?_
    · rintro ⟨i, j⟩ ⟨i', j'⟩ hp hpq
      have h₁ := hd (hlt i') hpq.le
      have h₂ := hd (hlt i) hpq.ge
      have h₃ := hd (a := 0) (hlt i) hp
      simp only at h₁ h₂ h₃ hpq
      rw [le_antisymm h₁ h₂] at hpq
      obtain rfl : i = i' := Fin.ext (by omega)
      exact Prod.ext rfl (Fin.ext (by simp only; omega))
    · rintro ⟨i, j⟩ hp y
      have h₃ := hd (a := 0) (hlt i) hp
      simp only at h₃
      obtain ⟨l, rfl⟩ : ∃ l : Fin m, j = l.succ := ⟨⟨j.1 - 1, by omega⟩, Fin.ext (by simp; omega)⟩
      rw [Fin.val_succ] at h₃
      have h₅ : i.1 < l.1 := by omega
      have hil : i < l.castSucc := h₅
      have hls : l.castSucc < l.succ := Fin.castSucc_lt_succ
      obtain ⟨a, a', b, b', h₁, h₂⟩ := exists_section_mul_add he hil y
      have hv (i' j') : F (single i l.castSucc a + single i l.succ a',
          single i l.castSucc b + single i l.succ (-b')) (i', j') =
          (if i' = i then (C.res₀ R a * N l.castSucc j' + C.res₀ R a' * N l.succ j') *
            (1 ⊗ₜ (t j' : C.A)) else 0) -
          N' i' i * (1 ⊗ₜ (t i : C.A)) * (if j' = l.castSucc then C.res₁ R b else
            if j' = l.succ then - C.res₁ R b' else 0) := by
        have e₀ (l a) : (C.res₀ R).mapMatrix (single i l a) = single i l (C.res₀ R a) := by
          ext i' j'
          rw [AlgHom.mapMatrix_apply, map_apply, single_apply, single_apply, apply_ite (C.res₀ R),
            map_zero]
        have e₁ (l a) : (C.res₁ R).mapMatrix (single i l a) = single i l (C.res₁ R a) := by
          ext i' j'
          rw [AlgHom.mapMatrix_apply, map_apply, single_apply, single_apply, apply_ite (C.res₁ R),
            map_zero]
        have e₂ (M : Matrix (Fin (m + 1)) (Fin (m + 1)) (R ⊗[k] C.A)) (l c) :
            (single i l c * M) i' j' = if i' = i then c * M l j' else 0 := by
          split_ifs with h
          · rw [h, single_mul_apply_same]
          · rw [single_mul_apply_of_ne _ _ _ _ _ h]
        have e₃ (M : Matrix (Fin (m + 1)) (Fin (m + 1)) (R ⊗[k] C.A)) (l c) :
            (M * single i l c) i' j' = if j' = l then M i' i * c else 0 := by
          split_ifs with h
          · rw [h, mul_single_apply_same]
          · rw [mul_single_apply_of_ne _ _ _ _ _ h]
        change ((C.res₀ R).mapMatrix (_ + _) * (N * D) - N' * D * (C.res₁ R).mapMatrix (_ + _) :
          Matrix (Fin (m + 1)) (Fin (m + 1)) (R ⊗[k] C.A)) i' j' = _
        rw [map_add, map_add, e₀, e₀, e₁, e₁, Matrix.add_mul, Matrix.mul_add, Matrix.sub_apply,
          Matrix.add_apply, Matrix.add_apply, e₂, e₂, e₃, e₃, mul_diagonal, mul_diagonal,
          mul_diagonal, map_neg]
        congr 1
        · split_ifs
          · ring
          · rw [add_zero]
        · by_cases h₁ : j' = l.castSucc
          · subst h₁
            simp [hls.ne]
          · simp [h₁]
      refine ⟨_, fun i' j' hij => ?_, (hv _ _).trans ?_, ?_⟩
      · have e₁ : ¬ (i = i' ∧ l.castSucc = j') := by
          rintro ⟨rfl, rfl⟩
          exact hij.not_gt hil
        have e₂ : ¬ (i = i' ∧ l.succ = j') := by
          rintro ⟨rfl, rfl⟩
          exact hij.not_gt (hil.trans hls)
        simp [single_apply_of_ne _ _ _ _ _ e₁, single_apply_of_ne _ _ _ _ _ e₂]
      · rw [if_pos rfl, if_neg hls.ne', if_pos rfl, hN' i i le_rfl, one_apply_eq, hN _ _ le_rfl,
          one_apply_eq, h l, h₂]
        ring
      · rintro ⟨i', j'⟩ hq
        have h₄ := hd (hlt i) hq.le
        simp only [Fin.val_succ] at h₄ hq
        rw [hv]
        rcases lt_trichotomy i' i with hi | rfl | hi
        · rw [if_neg hi.ne, if_neg, if_neg, mul_zero, sub_zero]
          · rintro rfl
            rw [Fin.lt_def] at hi
            rw [Fin.val_succ] at h₄
            omega
          · rintro rfl
            rw [Fin.lt_def] at hi
            rw [Fin.val_castSucc] at h₄ hq
            rw [show l.1 - i'.1 = l.1 + 1 - i.1 by omega] at hq
            omega
        · have hj : j' < l.succ := by
            rw [Fin.lt_def, Fin.val_succ]
            by_contra! hj
            rw [show j'.1 - i'.1 = l.1 + 1 - i'.1 by omega] at hq
            exact hq.false
          rw [if_pos rfl, hN _ _ hj.le, one_apply_ne hj.ne', mul_zero, add_zero, hN' _ _ le_rfl,
            one_apply_eq, one_mul, if_neg hj.ne]
          rcases (Fin.le_castSucc_iff.2 hj).lt_or_eq with hj | rfl
          · rw [hN _ _ hj.le, one_apply_ne hj.ne', if_neg hj.ne]
            simp
          · rw [hN _ _ le_rfl, one_apply_eq, mul_one, if_pos rfl, h₁, sub_self]
        · rw [if_neg hi.ne', hN' _ _ hi.le, one_apply_ne hi.ne', zero_mul, zero_mul, sub_zero]
    · rintro ⟨i, j⟩ hp
      have h₃ := Nat.lt_of_mul_lt_mul_right ((Nat.le_add_right _ _).trans_lt hp)
      simp only at h₃
      have h₄ : N i j = N' i j := by
        rcases le_or_gt j i with hij | hij
        · rw [hN _ _ hij, hN' _ _ hij]
        · obtain ⟨l, rfl, rfl⟩ : ∃ l : Fin m, i = l.castSucc ∧ j = l.succ := by
            rw [Fin.lt_def] at hij
            exact ⟨⟨i.1, by omega⟩, rfl, Fin.ext (by simp; omega)⟩
          rw [h, h']
      change - ((C.res₀ R).mapMatrix 1 * (N * D) - N' * D * (C.res₁ R).mapMatrix 1 :
          Matrix (Fin (m + 1)) (Fin (m + 1)) (R ⊗[k] C.A)) i j = 0
      rw [map_one, map_one, Matrix.one_mul, Matrix.mul_one, Matrix.sub_apply, mul_diagonal,
        mul_diagonal, h₄, sub_self, neg_zero]
  refine ⟨1 + v.1, 1 + v.2, fun i j hij => by simp [hv i j hij], ?_⟩
  have h₂ : F ((1, 1) + v) = 0 := by rw [map_add, h₁, add_neg_cancel]
  exact Matrix.ext fun i j => sub_eq_zero.1 (congrFun h₂ (i, j))

end MainEquivalence

end
