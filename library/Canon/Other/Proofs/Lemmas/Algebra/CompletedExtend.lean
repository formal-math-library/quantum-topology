import Canon.Other.Proofs.Algebra.CompletedRMatrix

/-!
# Composites of continuous extensions

Rules for composing `HAdic.extend` with itself, with maps applied in each degree and with the
inclusions of legs, and the vanishing of an extension on a closed ideal.
-/

open scoped TensorProduct
open PowerSeries

noncomputable section

namespace Canon.HAdic

variable {k : Type*} [CommRing k] {A B C : Type*} [Ring A] [Algebra k A] [Ring B] [Algebra k B]
  [Ring C] [Algebra k C] {n : ℕ}

theorem extend_extend (φ : B →ₐ[k] PowerSeries C) (ψ : A →ₐ[k] PowerSeries B) (u : PowerSeries A) :
    extend ((extend φ).comp ψ) u = extend φ (extend ψ u) := by
  refine PowerSeries.ext fun N ↦ ?_
  simp only [coeff_extend, AlgHom.comp_apply, map_sum, Finset.sum_sigma']
  apply Finset.sum_nbij' (fun ⟨⟨i, _⟩, ⟨l, m⟩⟩ ↦ ⟨(i + l, m), (i, l)⟩)
    (fun ⟨⟨_, j⟩, ⟨l, m⟩⟩ ↦ ⟨(l, m + j), (m, j)⟩) <;>
    aesop (add simp [add_assoc])

theorem extend_map_left (g : B →ₐ[k] C) (φ : A →ₐ[k] PowerSeries B) (u : PowerSeries A) :
    extend ((mapAlgHom g).comp φ) u = mapAlgHom g (extend φ u) := by
  refine PowerSeries.ext fun N ↦ ?_
  simp [coeff_extend, mapAlgHom_apply]

theorem extend_map_right (φ : B →ₐ[k] PowerSeries C) (g : A →ₐ[k] B) (u : PowerSeries A) :
    extend φ (mapAlgHom g u) = extend (φ.comp g) u := by
  refine PowerSeries.ext fun N ↦ ?_
  simp [coeff_extend, mapAlgHom_apply]

theorem map_extend_map {D : Type*} [Ring D] [Algebra k D] (g : C →ₐ[k] D)
    (φ : B →ₐ[k] PowerSeries C) (f : A →ₐ[k] B) (u : PowerSeries A) :
    mapAlgHom g (extend φ (mapAlgHom f u)) = extend ((mapAlgHom g).comp (φ.comp f)) u := by
  rw [extend_map_left, extend_map_right]

theorem map_extend_extend {D : Type*} [Ring D] [Algebra k D] (g : C →ₐ[k] D)
    (φ : B →ₐ[k] PowerSeries C) (ψ : A →ₐ[k] PowerSeries B) (u : PowerSeries A) :
    mapAlgHom g (extend φ (extend ψ u)) = extend ((mapAlgHom g).comp ((extend φ).comp ψ)) u := by
  rw [extend_map_left, extend_extend]

theorem extend_apply_C (φ : A →ₐ[k] PowerSeries B) (x : A) : extend φ (PowerSeries.C x) = φ x := by
  refine PowerSeries.ext fun N ↦ ?_
  rw [coeff_extend, Finset.sum_eq_single (0, N)]
  · simp
  · intro p hp hne
    have : p.1 ≠ 0 := fun h ↦ hne (Prod.ext h (by simpa [h] using Finset.mem_antidiagonal.1 hp))
    simp [coeff_C, this]
  · simp

theorem extend_constSeries_comp (g : A →ₐ[k] B) (u : PowerSeries A) :
    extend ((constSeries k B).comp g) u = mapAlgHom g u := by
  refine PowerSeries.ext fun N ↦ ?_
  rw [coeff_extend, Finset.sum_eq_single (N, 0)]
  · simp [constSeries, mapAlgHom_apply]
  · intro p hp hne
    have : p.2 ≠ 0 := fun h ↦ hne (Prod.ext (by simpa [h] using Finset.mem_antidiagonal.1 hp) h)
    simp [constSeries, coeff_C, this]
  · simp

theorem mapAlgHom_placeLegs_legSeries {m : ℕ} (σ : Fin m ↪ Fin n) (i : Fin m)
    (u : PowerSeries A) :
    mapAlgHom (placeLegs (k := k) σ) (legSeries i u) = legSeries (σ i) u := by
  refine PowerSeries.ext fun N ↦ ?_
  simp [-PiTensorProduct.singleAlgHom_apply, legSeries, mapAlgHom_apply, placeLegs]

theorem flip_flip (u : PowerSeries (⨂[k] _ : Fin 2, A)) : flip (flip u) = u := by
  have e : (placeLegs (k := k) (A := A) ⟨![1, 0], by decide⟩).comp
      (placeLegs ⟨![(1 : Fin 2), 0], by decide⟩) = AlgHom.id k _ :=
    PiTensorProduct.algHom_ext fun i ↦ AlgHom.ext fun x ↦ by
      fin_cases i <;> simp [-PiTensorProduct.singleAlgHom_apply, placeLegs]
  refine PowerSeries.ext fun N ↦ ?_
  simp only [flip, mapAlgHom_apply, coeff_map]
  exact DFunLike.congr_fun e _

/-- Conjugation passes through extensions. -/
theorem extend_conj (φ ψ : B →ₐ[k] PowerSeries C) (P Q : PowerSeries C) (h : ∀ a, ψ a = P * φ a * Q)
    (u : PowerSeries B) : extend ψ u = P * extend φ u * Q := by
  refine PowerSeries.ext fun N ↦ ?_
  simp only [coeff_extend, h, PowerSeries.coeff_mul, Finset.sum_mul, Finset.mul_sum,
    Finset.sum_sigma']
  apply Finset.sum_nbij'
      (fun ⟨⟨i, _⟩, ⟨⟨_, y⟩, ⟨a, j⟩⟩⟩ ↦ ⟨(a + (i + j), y), ⟨(a, i + j), (i, j)⟩⟩)
      (fun ⟨⟨_, y⟩, ⟨⟨a, _⟩, ⟨i, j⟩⟩⟩ ↦ ⟨(i, (a + j) + y), ⟨(a + j, y), (a, j)⟩⟩) <;>
    aesop (add simp [add_assoc, add_left_comm, add_comm])

/-- An extension which kills the generators of the closed ideal kills it. -/
theorem extend_eq_zero_of_mem_closedSpan {S : Set (PowerSeries A)} (φ : A →ₐ[k] PowerSeries B)
    (hS : ∀ x ∈ S, extend φ x = 0) {u : PowerSeries A} (hu : u ∈ closedSpan S) :
    extend φ u = 0 :=
  map_eq_zero_of_mem_closedSpan (extend φ).toRingHom hS (fun N m hm ↦ by
    refine (coeff_extend φ _ m).trans (Finset.sum_eq_zero fun p hp ↦ ?_)
    have := Finset.mem_antidiagonal.1 hp
    simp [coeff_X_pow, show p.1 ≠ N by omega]) hu

/-- An extension which kills the generators of a closed ideal agrees on congruent series. -/
theorem extend_eq_of_sub_mem_closedSpan {S : Set (PowerSeries A)} (φ : A →ₐ[k] PowerSeries B)
    (hS : ∀ x ∈ S, extend φ x = 0) {u v : PowerSeries A} (h : u - v ∈ closedSpan S) :
    extend φ u = extend φ v := by
  rw [← sub_eq_zero, ← map_sub]
  exact extend_eq_zero_of_mem_closedSpan φ hS h

end Canon.HAdic

end
