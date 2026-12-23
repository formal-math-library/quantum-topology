/-
The two-cone group as a filling of the bundle over the sphere less four points.
-/
import Canon.Lemmas.Manifold3.SeifertIsotopy.TwoConeIso
import Canon.Lemmas.NormalSurfaces.SeifertClass.FillingGroup

/-!
# Fillings of all cones but one

Over the sphere with three cone points and a regular point left out the group of the bundle is
free on the cones times the fibre. Killing the relators of the regular point and of two of the
cones gives a two-cone group, in which the third cone is the inverse of the product of the two,
times a power of the fibre. Conjugates and isomorphic copies of two-cone groups are two-cone
groups.

## Main results

* `Manifold3.IsTwoConeGroup.map_mulEquiv`: an isomorphic copy.
* `Manifold3.isTwoConeGroup_of_filling`: the filling.
-/

universe u v

namespace Manifold3

open NormalSurfaces.SeifertClass

/-- An isomorphic copy of a two-cone group is a two-cone group. -/
theorem IsTwoConeGroup.map_mulEquiv {P : Type u} [Group P] {P' : Type v} [Group P'] {q r : ℕ}
    {a b : ℤ} {x y h : P} (hP : IsTwoConeGroup q r a b x y h) (e : P ≃* P') :
    IsTwoConeGroup q r a b (e x) (e y) (e h) where
  closure_eq := by
    have h1 := congrArg (Subgroup.map (e : P →* P')) hP.closure_eq
    rwa [MonoidHom.map_closure, Subgroup.map_top_of_surjective _ e.surjective, Set.image_insert_eq,
      Set.image_insert_eq, Set.image_singleton] at h1
  commute_left := hP.commute_left.map e
  commute_right := hP.commute_right.map e
  rel_left := by rw [← map_pow, ← map_zpow, ← map_mul, hP.rel_left, map_one]
  rel_right := by rw [← map_pow, ← map_zpow, ← map_mul, hP.rel_right, map_one]
  exists_hom X Y H h₁ h₂ h₃ h₄ :=
    let ⟨ψ, e₁, e₂, e₃⟩ := hP.exists_hom X Y H h₁ h₂ h₃ h₄
    ⟨ψ.comp (e.symm : P' →* P), by simp [e₁], by simp [e₂], by simp [e₃]⟩

/-- The product of the cones in the generators of the bundle. -/
theorem lift_baseWord_sphere {E : Type u} [Group E] (f : Option (Gen true 0 3) → E) :
    FreeGroup.lift f (liftWord (baseWord true 0 3)) =
      f (some (cone 0)) * f (some (cone 1)) * f (some (cone 2)) := by
  have h : List.finRange 3 = [0, 1, 2] := rfl
  simp [baseWord, surfaceWord, liftWord, h, mul_assoc]

variable {E : Type u} [Group E] {P : Type v} [Group P] {x : Option (Gen true 0 3) → E}

/-- **Filling all cones but one gives a two-cone group.** -/
theorem isTwoConeGroup_of_filling (hx : IsTwistedFree x) (π : E →* P)
    (hπ : Function.Surjective π) {α : Fin 3 → ℕ} {β : Fin 3 → ℤ} {b : ℤ} (i : Fin 3)
    (hbase : π (x (some (cone 0)) * x (some (cone 1)) * x (some (cone 2))) = π (x none) ^ b)
    (hcone : ∀ j, j ≠ i → π (x (some (cone j)) ^ α j * x none ^ β j) = 1)
    (hext : ∀ {G : Type} [Group G] (θ : E →* G),
      θ (x (some (cone 0)) * x (some (cone 1)) * x (some (cone 2))) = θ (x none) ^ b →
      (∀ j, j ≠ i → θ (x (some (cone j)) ^ α j * x none ^ β j) = 1) →
        ∃ φ : P →* G, ∀ e, φ (π e) = θ e) :
    IsTwoConeGroup (α (i + 1)) (α (i + 2)) (β (i + 1)) (β (i + 2))
        (π (x (some (cone (i + 1))))) (π (x (some (cone (i + 2))))) (π (x none)) ∧
      π (x (some (cone i))) =
        (π (x (some (cone (i + 1)))) * π (x (some (cone (i + 2)))))⁻¹ * π (x none) ^ b := by
  set X := π (x (some (cone (i + 1)))) with hX
  set Y := π (x (some (cone (i + 2)))) with hY
  set H := π (x none) with hH
  have hcomm : ∀ a : Fin 3, Commute (π (x (some (cone a)))) H := fun a => by
    have h1 := congrArg π (hx.conj (cone a))
    simp only [baseSign, Units.val_one, zpow_one, map_mul, map_inv] at h1
    exact mul_inv_eq_iff_eq_mul.1 h1
  have hne : ∀ j : Fin 3, j + 1 ≠ j ∧ j + 2 ≠ j := by decide
  have hthird : π (x (some (cone i))) = (X * Y)⁻¹ * H ^ b := by
    have hc : ∀ a : Fin 3, Commute (π (x (some (cone a)))) (H ^ b) := fun a =>
      (hcomm a).zpow_right b
    rw [map_mul, map_mul] at hbase
    simp only [hX, hY]
    fin_cases i
    · show π (x (some (cone 0))) = (π (x (some (cone 1))) * π (x (some (cone 2))))⁻¹ * H ^ b
      rw [((hc 1).mul_left (hc 2)).inv_left.eq]
      exact eq_mul_inv_of_mul_eq (by rw [← mul_assoc]; exact hbase)
    · show π (x (some (cone 1))) = (π (x (some (cone 2))) * π (x (some (cone 0))))⁻¹ * H ^ b
      rw [mul_inv_rev, mul_assoc, ((hc 2).inv_left).eq, ← hbase]
      group
    · show π (x (some (cone 2))) = (π (x (some (cone 0))) * π (x (some (cone 1))))⁻¹ * H ^ b
      rw [← hbase]
      group
  refine ⟨⟨?_, hcomm _, hcomm _, ?_, ?_, ?_⟩, hthird⟩
  · have h1 := congrArg (Subgroup.map π) hx.closure_eq
    rw [MonoidHom.map_closure, Subgroup.map_top_of_surjective _ hπ] at h1
    rw [eq_top_iff, ← h1, Subgroup.closure_le]
    have hall : ∀ i j : Fin 3, j = i ∨ j = i + 1 ∨ j = i + 2 := by decide
    have hXm : X ∈ Subgroup.closure {X, Y, H} := Subgroup.subset_closure (by simp)
    have hYm : Y ∈ Subgroup.closure {X, Y, H} := Subgroup.subset_closure (by simp)
    have hHm : H ∈ Subgroup.closure {X, Y, H} := Subgroup.subset_closure (by simp)
    rintro _ ⟨_, ⟨_ | j | ⟨k, -⟩, rfl⟩, rfl⟩
    · exact hHm
    · rcases hall i j with rfl | rfl | rfl
      · rw [hthird]
        exact mul_mem (inv_mem (mul_mem hXm hYm)) (zpow_mem hHm b)
      · exact hXm
      · exact hYm
    · exact k.elim0
  · rw [← map_pow, ← map_zpow, ← map_mul]
    exact hcone _ (hne i).1
  · rw [← map_pow, ← map_zpow, ← map_mul]
    exact hcone _ (hne i).2
  · intro G _ X' Y' H' h₁ h₂ h₃ h₄
    let f : Fin 3 → G := fun j =>
      if j = i + 1 then X' else if j = i + 2 then Y' else (X' * Y')⁻¹ * H' ^ b
    have hH' : Commute ((X' * Y')⁻¹ * H' ^ b) H' :=
      (h₁.mul_left h₂).inv_left.mul_left ((Commute.refl H').zpow_left b)
    obtain ⟨θ, hθ⟩ := hx.exists_hom
      (fun a => a.elim H' (Sum.elim f fun k => k.1.elim0)) fun a => by
      rcases a with j | ⟨k, -⟩
      · have hj : Commute (f j) H' := by
          simp only [f]
          split_ifs
          exacts [h₁, h₂, hH']
        show f j * H' * (f j)⁻¹ = H' ^ ((1 : ℤˣ) : ℤ)
        rw [hj.eq, mul_inv_cancel_right, Units.val_one, zpow_one]
      · exact k.elim0
    have hθc : ∀ j, θ (x (some (cone j))) = f j := fun j => hθ _
    have hθh : θ (x none) = H' := hθ none
    have hf1 : f (i + 1) = X' := if_pos rfl
    have hf2 : f (i + 2) = Y' :=
      (if_neg ((by decide : ∀ j : Fin 3, j + 2 ≠ j + 1) i)).trans (if_pos rfl)
    obtain ⟨φ, hφ⟩ := hext θ (by
      rw [map_mul, map_mul, hθc, hθc, hθc, hθh]
      have hc1 : Commute X' (H' ^ b) := h₁.zpow_right b
      have hc2 : Commute Y' (H' ^ b) := h₂.zpow_right b
      simp only [f]
      fin_cases i <;> simp
      · rw [mul_assoc, mul_assoc, ((hc1.mul_left hc2)).symm.eq]
        group
      · rw [show Y' * (Y'⁻¹ * X'⁻¹ * H' ^ b) = X'⁻¹ * H' ^ b by group, mul_assoc,
          hc1.symm.eq, inv_mul_cancel_left]
      · group) fun j hj => by
      rw [map_mul, map_pow, map_zpow, hθc, hθh]
      have hall : ∀ i j : Fin 3, j ≠ i → j = i + 1 ∨ j = i + 2 := by decide
      rcases hall i j hj with rfl | rfl
      · rw [hf1, h₃]
      · rw [hf2, h₄]
    exact ⟨φ, (hφ _).trans ((hθc _).trans hf1), (hφ _).trans ((hθc _).trans hf2),
      (hφ _).trans hθh⟩

end Manifold3
