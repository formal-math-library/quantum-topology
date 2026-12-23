import Canon.Lemmas.Zigzag.Faithful.Elements

/-!
# Products of the basis of the zigzag algebra

The products of an element with the idempotents, arrows and loops, from either side.

-/

universe u

namespace ZigzagAlgebra

variable {k : Type u} [Field k] {m : ℕ}

@[simp] theorem e_idem (i : Fin m) : (e i : ZigzagAlgebra k m).idem = Pi.single i 1 := rfl
@[simp] theorem e_arrow (i : Fin m) : (e i : ZigzagAlgebra k m).arrow = 0 := rfl
@[simp] theorem e_loop (i : Fin m) : (e i : ZigzagAlgebra k m).loop = 0 := rfl
@[simp] theorem X_idem (i : Fin m) : (X i : ZigzagAlgebra k m).idem = 0 := rfl
@[simp] theorem X_arrow (i : Fin m) : (X i : ZigzagAlgebra k m).arrow = 0 := rfl
@[simp] theorem X_loop (i : Fin m) : (X i : ZigzagAlgebra k m).loop = Pi.single i 1 := rfl
@[simp] theorem arrowVec_idem (j i : Fin m) : (arrowVec j i : ZigzagAlgebra k m).idem = 0 := rfl
@[simp] theorem arrowVec_loop (j i : Fin m) : (arrowVec j i : ZigzagAlgebra k m).loop = 0 := rfl

@[simp] theorem arrowAt_e (l j i : Fin m) : (e l : ZigzagAlgebra k m).arrowAt j i = 0 := by
  simp [arrowAt]

@[simp] theorem arrowAt_X (l j i : Fin m) : (X l : ZigzagAlgebra k m).arrowAt j i = 0 := by
  simp [arrowAt]

/-- Being neighbours, for vertices of the chain. -/
theorem arrowVec_eq_zero {j i : Fin m} (h : ¬((j : ℕ) + 1 = i ∨ (i : ℕ) + 1 = j)) :
    (arrowVec j i : ZigzagAlgebra k m) = 0 := by
  ext p
  · rfl
  · obtain ⟨⟨a, b⟩, hp⟩ := p
    simp only [arrowVec, zero_arrow, Pi.zero_apply]
    exact if_neg fun hab => by cases hab; exact h hp
  · rfl

theorem arrowAt_arrowVec (b a j i : Fin m) :
    (arrowVec b a : ZigzagAlgebra k m).arrowAt j i =
      if ((j : ℕ) + 1 = i ∨ (i : ℕ) + 1 = j) ∧ (j, i) = (b, a) then 1 else 0 := by
  unfold arrowAt arrowVec
  split_ifs <;> simp_all

@[simp] theorem sum_idem {ι : Type*} (s : Finset ι) (f : ι → ZigzagAlgebra k m) :
    (∑ x ∈ s, f x).idem = ∑ x ∈ s, (f x).idem :=
  map_sum (AddMonoidHom.mk' (fun a : ZigzagAlgebra k m => a.idem) fun _ _ => rfl) f s

@[simp] theorem sum_arrow {ι : Type*} (s : Finset ι) (f : ι → ZigzagAlgebra k m) :
    (∑ x ∈ s, f x).arrow = ∑ x ∈ s, (f x).arrow :=
  map_sum (AddMonoidHom.mk' (fun a : ZigzagAlgebra k m => a.arrow) fun _ _ => rfl) f s

@[simp] theorem sum_loop {ι : Type*} (s : Finset ι) (f : ι → ZigzagAlgebra k m) :
    (∑ x ∈ s, f x).loop = ∑ x ∈ s, (f x).loop :=
  map_sum (AddMonoidHom.mk' (fun a : ZigzagAlgebra k m => a.loop) fun _ _ => rfl) f s

/-- An element times `e_i`, in coordinates. -/
theorem mul_e (a : ZigzagAlgebra k m) (i : Fin m) :
    a * e i = a.idem i • e i + a.loop i • X i + ∑ j, a.arrowAt j i • arrowVec j i := by
  ext x
  · simp [Pi.single_apply]; split_ifs with h <;> simp [h]
  · obtain ⟨⟨b, c⟩, hp⟩ := x
    by_cases hc : c = i
    · subst hc
      simp [arrowVec]
      rw [arrowAt, dif_pos hp]
    · simp [arrowVec, hc]
  · simp [Pi.single_apply]; split_ifs with h <;> simp [h]

/-- `e_i` times an element, in coordinates. -/
theorem e_mul (a : ZigzagAlgebra k m) (i : Fin m) :
    e i * a = a.idem i • e i + a.loop i • X i + ∑ j, a.arrowAt i j • arrowVec i j := by
  ext x
  · simp [Pi.single_apply]; split_ifs with h <;> simp [h]
  · obtain ⟨⟨b, c⟩, hp⟩ := x
    by_cases hb : b = i
    · subst hb
      simp [arrowVec]
      rw [arrowAt, dif_pos hp]
    · simp [arrowVec, hb]
  · simp [Pi.single_apply]; split_ifs with h <;> simp [h]

theorem mul_X (a : ZigzagAlgebra k m) (i : Fin m) : a * X i = a.idem i • X i := by
  ext x <;> simp [Pi.single_apply, mul_comm]
  split_ifs with h <;> simp [h]

theorem X_mul (a : ZigzagAlgebra k m) (i : Fin m) : X i * a = a.idem i • X i := by
  ext x <;> simp [Pi.single_apply, mul_comm]
  split_ifs with h <;> simp [h]

theorem mul_arrowVec (a : ZigzagAlgebra k m) {j i : Fin m}
    (h : (j : ℕ) + 1 = i ∨ (i : ℕ) + 1 = j) :
    a * arrowVec j i = a.idem j • arrowVec j i + a.arrowAt i j • X i := by
  ext x
  · simp
  · simp [arrowVec]; split_ifs with hx <;> simp [hx]
  · simp only [mul_loop, arrowVec_idem, arrowVec_loop, arrowAt_arrowVec, add_loop, smul_loop,
      X_loop]
    by_cases hx : x = i
    · subst hx
      simp [Prod.mk.injEq]
      rw [Finset.sum_eq_single j (fun b _ hb => by simp [hb]) (by simp)]
      simp [h]
    · simp [hx, Prod.mk.injEq]

theorem arrowVec_mul (a : ZigzagAlgebra k m) {j i : Fin m}
    (h : (j : ℕ) + 1 = i ∨ (i : ℕ) + 1 = j) :
    arrowVec j i * a = a.idem i • arrowVec j i + a.arrowAt i j • X j := by
  ext x
  · simp
  · simp [arrowVec, mul_comm]; split_ifs with hx <;> simp [hx]
  · simp only [mul_loop, arrowVec_idem, arrowVec_loop, arrowAt_arrowVec, add_loop, smul_loop,
      X_loop]
    by_cases hx : x = j
    · subst hx
      simp [Prod.mk.injEq]
      rw [Finset.sum_eq_single i (fun b _ hb => by simp [hb]) (by simp)]
      simp [h]
    · simp [hx, Prod.mk.injEq]

theorem X_mem (i : Fin m) : (X i : ZigzagAlgebra k m) * e i = X i := by
  rw [X_mul]; simp

end ZigzagAlgebra
